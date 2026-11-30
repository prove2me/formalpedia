-- Prove2me | solution 1 for GlobalTheory.LatDom.finite_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:25:09.238705+00:00
-- url     : https://prove2.me/submissions/d2ebf1c7-991f-4c21-aec0-93f34197ceef

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_20.hex_36.Thm_GlobalTheory_LatDom_exists_denominator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin j → E)) (hΛ : Submodule.IsLattice E Λ) (C : ℝ) :
    {γ : GL (Fin j) E | γ ∈ autSub Λ ∧ ∀ w a b, ‖emb γ w a b‖ ≤ C}.Finite := by
  obtain ⟨N, hN, h⟩ := exists_denominator Λ hΛ
  set B : ℝ := (∑ φ : E →+* ℂ, ‖φ N‖) * C
  have hf := NumberField.Embeddings.finite_of_norm_le E ℂ B
  refine Set.Finite.of_finite_image (f := fun γ : GL (Fin j) E => fun a b => N * (γ : Matrix (Fin j) (Fin j) E) a b)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hf).subset ?_) ?_
  · rintro _ ⟨γ, ⟨hγ, hb⟩, rfl⟩ a b
    refine ⟨h γ hγ a b, fun φ => ?_⟩
    rw [map_mul, norm_mul]
    have h1 : ‖φ ((γ : Matrix (Fin j) (Fin j) E) a b)‖ ≤ C := by
      have := hb (InfinitePlace.mk φ) a b
      rwa [emb, InfinitePlace.norm_embedding_eq, InfinitePlace.apply] at this
    refine mul_le_mul ?_ h1 (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    exact Finset.single_le_sum (f := fun φ : E →+* ℂ => ‖φ N‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
  · intro γ _ δ _ hγδ
    apply Units.ext
    ext a b
    exact mul_left_cancel₀ hN (congrFun (congrFun hγδ a) b)
end GlobalTheory.LatDom
