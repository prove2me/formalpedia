-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_wpol_indep_0e14e6d6c86c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:31:43.375427+00:00
-- url     : https://prove2.me/submissions/817179ea-cde9-4953-b5e8-6431010aee69

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_e0.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_renFr_algebraMap_8c1250716e06
import Theorems.hex_49.hex_49.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_sp_eA_37e78badf54f
import Theorems.hex_ee.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_sp_eD_70f3dc7fe2c0
import Theorems.hex_b9.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_idx_inj_511dd78b4e53
import Theorems.hex_b8.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_specAll_pivotMinor_c91c9c018f7c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution : AlgebraicIndependent F (wpol F Ψ h) := by
  refine AlgebraicIndependent.of_comp (aeval (sp F Ψ h)) ?_
  have hfun : ⇑(aeval (sp F Ψ h)) ∘ wpol F Ψ h =
      ⇑(IsScalarTower.toAlgHom F (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n)) ∘
        ((X : Ψ × Fin n × Fin n → MvPolynomial (Ψ × Fin n × Fin n) F) ∘ idx Ψ h) := by
    funext q
    rcases q with ⟨τ, a, b, hab⟩ | ⟨τ, a, b, hab⟩
    · simp only [Function.comp_apply, wpol, Sum.elim_inl, idx, IsScalarTower.toAlgHom_apply]
      rw [aeval_rename, sp_eA, ← comp_aeval_apply, FlagRatioTrdeg.specAll_pivotMinor F Ψ j τ a b hab]
      rw [φA, renFr_algebraMap, rename_X]
    · simp only [Function.comp_apply, wpol, Sum.elim_inr, idx, IsScalarTower.toAlgHom_apply]
      rw [aeval_rename, sp_eD, ← comp_aeval_apply, FlagRatioTrdeg.specAll_pivotMinor F Ψ (n - j) τ a b hab]
      rw [φD, renFr_algebraMap, rename_X]
  rw [hfun]
  refine AlgebraicIndependent.map' ?_ (IsFractionRing.injective _ _)
  exact (algebraicIndependent_X _ F).comp _ (idx_inj Ψ h)
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
