-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_scaleHom_dc6904c41a90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:19:39.510961+00:00
-- url     : https://prove2.me/submissions/7ac62a3b-89a8-4593-905c-562cdb42825a

import Mathlib
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_23.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtScale
import Theorems.hex_09.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_X_inl_40cf3aabf5c3
import Theorems.hex_48.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_X_inr_27562e00ab8c
import Theorems.hex_35.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_C_7e434d32d445
import Theorems.hex_44.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
import Theorems.hex_e9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
import Theorems.hex_7c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointScale
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {R : Type} [CommRing R]
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointScale
theorem _root_.solution (D : ComponentData II Ψ K ι Ω E) (s t : K ⊕ (Ψ × Fin (D.N - 1)) → R)
    (h : ∀ β, t β * s β = 1) (p : MvPolynomial (GV D) R) : scaleHom D s (scaleHom D t p) = p := by
  have : (scaleHom D s).comp (scaleHom D t) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    rintro (β | g)
    · simp only [AlgHom.comp_apply, scaleHom_X_inl, map_mul, scaleHom_C, AlgHom.id_apply]
      rw [← mul_assoc, ← C_mul, h, C_1, one_mul]
    · simp [scaleHom_X_inr]
  exact AlgHom.congr_fun this p
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointScale
