-- Prove2me | solution 1 for Formalism.L2.SG.Pf.loc_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:09.295423+00:00
-- url     : https://prove2.me/submissions/7de7fdd9-4746-4f05-be64-3923971c4819

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_e9.hex_0c.Def_Lemmata_GeneralBFactRightLast_Slot
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3f.hex_e0.Thm_Formalism_MainNotions_BridgeCSchur_umat_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
variable (I : AutInst) {H : InfinitePlace I.F → Type} [∀ v, NormedAddCommGroup (H v)]
  [∀ v, InnerProductSpace ℂ (H v)]
  {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
namespace Formalism.L2.SG.Pf
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {σ : Matrix (Fin n) (Fin n) ℂ → (K →L[ℂ] K)} (hU : IsURepOn (UJset ε) σ) (hI : IsIrredOn (UJset ε) σ)
    {w : K} (hw : ‖w‖ = 1) :
    (Submodule.span ℂ (Set.range fun g : Formalism.REAL.UJ ε => σ (umat g) w)).topologicalClosure = ⊤ := by
  classical
  obtain ⟨⟨h1, hmul⟩, hiso, hcont⟩ := hU
  obtain ⟨sp, hsp⟩ : ∃ sp : Submodule ℂ K,
      sp = Submodule.span ℂ (Set.range fun g : Formalism.REAL.UJ ε => σ (umat g) w) := ⟨_, rfl⟩
  rw [← hsp]
  have hJJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
    rw [Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    split_ifs <;> norm_num

  have hunit : ∀ m ∈ UJset ε, ∃ g : Formalism.REAL.UJ ε, umat g = m := by
    intro m hm
    have hm' : (Matrix.conjTranspose m) * Formalism.REAL.Jm ε * m = Formalism.REAL.Jm ε := hm
    have hl : Formalism.REAL.Jm ε * (Matrix.conjTranspose m) * Formalism.REAL.Jm ε * m = 1 := by
      have e : Formalism.REAL.Jm ε * (Matrix.conjTranspose m) * Formalism.REAL.Jm ε * m = Formalism.REAL.Jm ε * ((Matrix.conjTranspose m) * Formalism.REAL.Jm ε * m) := by
        simp only [Matrix.mul_assoc]
      rw [e, hm', hJJ]
    have hr : m * (Formalism.REAL.Jm ε * (Matrix.conjTranspose m) * Formalism.REAL.Jm ε) = 1 := mul_eq_one_comm.mp hl
    exact ⟨⟨⟨m, Formalism.REAL.Jm ε * (Matrix.conjTranspose m) * Formalism.REAL.Jm ε, hr, hl⟩, hm⟩, rfl⟩
  have hinv : ∀ m ∈ UJset ε, ∀ v ∈ sp.topologicalClosure, σ m v ∈ sp.topologicalClosure := by
    intro m hm v hv
    obtain ⟨g', rfl⟩ := hunit m hm
    have hspan : sp ≤ sp.comap (σ (umat g') : K →ₗ[ℂ] K) := by
      rw [hsp, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change σ (umat g') (σ (umat g) w) ∈ Submodule.span ℂ (Set.range fun g : Formalism.REAL.UJ ε => σ (umat g) w)
      rw [← ContinuousLinearMap.comp_apply,
        ← hmul _ (Formalism.MainNotions.BridgeCSchur.umat_mem g') _ (Formalism.MainNotions.BridgeCSchur.umat_mem g)]
      exact Submodule.subset_span ⟨g' * g, rfl⟩
    have hcl : sp.topologicalClosure ≤ sp.topologicalClosure.comap (σ (umat g') : K →ₗ[ℂ] K) := by
      apply Submodule.topologicalClosure_minimal
      · exact hspan.trans (Submodule.comap_mono (Submodule.le_topologicalClosure _))
      · exact (Submodule.isClosed_topologicalClosure _).preimage (σ (umat g')).continuous
    exact hcl hv
  rcases hI _ (Submodule.isClosed_topologicalClosure _) hinv with h | h
  · exfalso
    have hw0 : w ∈ sp.topologicalClosure := by
      apply Submodule.le_topologicalClosure
      rw [hsp]
      exact Submodule.subset_span ⟨1, by simp [umat, h1]⟩
    rw [h, Submodule.mem_bot] at hw0
    rw [hw0, norm_zero] at hw
    exact zero_ne_one hw
  · exact h
end Formalism.L2.SG.Pf
