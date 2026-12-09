-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.LsG.ls_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:38:07.262596+00:00
-- url     : https://prove2.me/submissions/ead7657e-f475-423f-92dd-f7d84239b1dd

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_0a.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatWittTowerLevelStatement
import Definitions.hex_cf.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelRestrictionBijectiveStatement
import Definitions.hex_e8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlatStatement
import Definitions.hex_1e.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoZeroSub
import Definitions.hex_ab.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTowerStatement
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfLevelIsosStatement
import Definitions.hex_c2.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_LsSeqEq
import Theorems.hex_e5.hex_be.Thm_CrystallineSemistableComparison_Pb_LsG_seq_flat
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_29.hex_84.Thm_GlobalTheory_T_flat_witt_tower_level
import Theorems.hex_96.hex_72.Thm_GlobalTheory_T_lseq_of_flat_tower
import Theorems.hex_e1.hex_50.Thm_GlobalTheory_T_lseq_of_level_isos
import Theorems.hex_64.hex_b5.Thm_GlobalTheory_T_smooth_model_restriction_bijective
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open CrystallineSemistableComparison.Ls
namespace CrystallineSemistableComparison.Pb.LsG
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K)
    (hM : M.Sm) (j : ℕ) :
    Nonempty (CrystallineSemistableComparison.Tw.LSeq l (Wc.HS l (B.schFn M.p) r.ρ j) (Wc.HS l (B.schFn M.p) r.ρ (j + 1))) := by
  obtain ⟨ψ, hψ, hq, hc⟩ := seq_flat r M hM
  have hf := GlobalTheory.T.smooth_model_restriction_bijective r M hM
  have hfl : ∀ c, FlatL l c (Kt l (B.schFn M.p) r.ρ c) := fun c => GlobalTheory.T.flat_witt_tower_level l r.k _ (B.schFn M.p) r.ρ c
  have fwd : ∀ i n x, (tsys l (Kt l (B.schFn M.p) r.ρ) ψ hψ i).r n (resF l (B.schFn M.p) r.ρ (n + 1) i x) =
      resF l (B.schFn M.p) r.ρ n i ((Wc.HS l (B.schFn M.p) r.ρ i).r n x) := by
    intro i n x
    change (LinearEquiv.ofBijective _ (hψ n i)).symm ((prj l _ n).mapH i (resF l (B.schFn M.p) r.ρ (n + 1) i x)) = _
    rw [← hc n i x]
    exact (LinearEquiv.ofBijective _ (hψ n i)).symm_apply_apply _
  let E : ∀ i n, (Wc.HS l (B.schFn M.p) r.ρ i).M n ≃ₗ[WittVector l r.k] (Kt l (B.schFn M.p) r.ρ n).H i :=
    fun i n => LinearEquiv.ofBijective _ (hf n i)
  let e : ∀ i, Sys.Hom (tsys l (Kt l (B.schFn M.p) r.ρ) ψ hψ i) (Wc.HS l (B.schFn M.p) r.ρ i) (RingHom.id _) := fun i =>
    { f := fun n => (E i n).symm.toLinearMap
      comm := fun n y => by
        apply (E i n).injective
        change E i n ((Wc.HS l (B.schFn M.p) r.ρ i).r n ((E i (n + 1)).symm y)) = E i n ((E i n).symm _)
        rw [LinearEquiv.apply_symm_apply]
        have h1 := fwd i n ((E i (n + 1)).symm y)
        have h2 : resF l (B.schFn M.p) r.ρ (n + 1) i ((E i (n + 1)).symm y) = y := (E i (n + 1)).apply_symm_apply y
        exact h1.symm.trans (congrArg _ h2) }
  exact GlobalTheory.T.lseq_of_level_isos _ l _ _ _ _ (e j) (e (j + 1)) (fun n => (E j n).symm.bijective) (fun n => (E (j + 1) n).symm.bijective)
    (GlobalTheory.T.lseq_of_flat_tower _ l _ ψ hψ hfl hq j).some
end CrystallineSemistableComparison.Pb.LsG
