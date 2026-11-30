-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_genPtR_c89a5da9409c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:37:17.181103+00:00
-- url     : https://prove2.me/submissions/cd96313f-c0d9-4b03-8bc9-7b887631f930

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
theorem _root_.solution {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) (x : (Σ k, ι k) → R)
    (V : WedgeVals Pl R) (α : K ⊕ (Ψ × Fin (D.N - 1)) → R) (j : Σ k, Pl.ιY k) :
    scaleHom D α (genPtR Pl x V j) =
      genPtR Pl (fun p => α (Sum.inl p.1) * x p) (fun q m c => α (Sum.inr q) * V q m c) j := by
  rcases j with ⟨k | q, t⟩
  · show scaleHom D α (X (Sum.inl (Sum.inl k)) * C (x ⟨k, t⟩)) =
      X (Sum.inl (Sum.inl k)) * C (α (Sum.inl k) * x ⟨k, t⟩)
    rw [map_mul, scaleHom_X_inl, scaleHom_C, C_mul, mul_assoc]
    exact mul_left_comm _ _ _
  · show scaleHom D α (X (Sum.inl (Sum.inr q)) * ∑ c : Fin ((q.2 : ℕ) + 1) → Fin D.N,
        (∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (V q t c)) =
      X (Sum.inl (Sum.inr q)) * ∑ c : Fin ((q.2 : ℕ) + 1) → Fin D.N,
        (∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (α (Sum.inr q) * V q t c)
    have hs : (∑ c : Fin ((q.2 : ℕ) + 1) → Fin D.N,
        (∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (α (Sum.inr q) * V q t c) :
          MvPolynomial (GV D) R) =
        C (α (Sum.inr q)) * ∑ c : Fin ((q.2 : ℕ) + 1) → Fin D.N,
          (∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (V q t c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [C_mul, mul_left_comm]
    have hterm : ∀ c : Fin ((q.2 : ℕ) + 1) → Fin D.N,
        scaleHom D α ((∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (V q t c)) =
          (∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (V q t c) := fun c => by
      rw [map_mul, map_prod, scaleHom_C]
      simp only [scaleHom_X_inr]
    rw [hs, map_mul, scaleHom_X_inl, map_sum, Finset.sum_congr rfl fun c _ => hterm c, mul_assoc]
    exact mul_left_comm _ _ _
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointScale
