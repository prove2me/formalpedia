-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.LsG.seq_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:38:42.625386+00:00
-- url     : https://prove2.me/submissions/19e696e6-3b94-4217-9f63-409e1cf5e590

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_0a.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatWittTowerLevelStatement
import Definitions.hex_cf.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelRestrictionBijectiveStatement
import Definitions.hex_e8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlatStatement
import Definitions.hex_1e.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoZeroSub
import Definitions.hex_ab.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTowerStatement
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfLevelIsosStatement
import Definitions.hex_c2.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_LsSeqEq
import Theorems.hex_5f.hex_9e.Thm_CrystallineSemistableComparison_Pb_LsQ_seqflat0_pf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_29.hex_84.Thm_GlobalTheory_T_flat_witt_tower_level
import Theorems.hex_4b.hex_e0.Thm_GlobalTheory_T_quotient_reduction_bijective_of_flat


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
    (hM : M.Sm) : ∃ (ψ : ∀ n, Cx.Hom (Kt l (B.schFn M.p) r.ρ n) (quo l (Kt l (B.schFn M.p) r.ρ (n + 1)) n) (RingHom.id _))
      (_ : ∀ n j, Function.Bijective ((ψ n).mapH j)),
      (∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j)) ∧
      ∀ n j x, (ψ n).mapH j (resF l (B.schFn M.p) r.ρ n j ((Wc.HS l (B.schFn M.p) r.ρ j).r n x)) =
        (prj l (Kt l (B.schFn M.p) r.ρ (n + 1)) n).mapH j (resF l (B.schFn M.p) r.ρ (n + 1) j x) := by
  obtain ⟨ψ, hψ, hc⟩ := LsQ.seqflat0_pf r M hM
  have hfl : ∀ c, FlatL l c (Kt l (B.schFn M.p) r.ρ c) := fun c => GlobalTheory.T.flat_witt_tower_level l r.k _ (B.schFn M.p) r.ρ c
  exact ⟨ψ, hψ, fun m b h j => GlobalTheory.T.quotient_reduction_bijective_of_flat _ l _ _ m (ψ m) (hfl m) (hfl (m + 1)) (hψ m) b h j, hc⟩
end CrystallineSemistableComparison.Pb.LsG
