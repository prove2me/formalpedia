-- Prove2me | solution 1 for GlobalTheory.UnitriSection.Mb_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:13:03.785997+00:00
-- url     : https://prove2.me/submissions/e5a5f1e3-12a1-4f02-8304-d61061f06a38

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_69.hex_53.Thm_GlobalTheory_UnitriSection_unitriangularColumnEichlerMatrix_initialVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
variable {R σ J P T}
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (k c : Fin (r + 1))
    (hck : c ≤ k) : Mb R σ J P T x k *ᵥ yv R P x c = yv R P x c := by
  show Mb R σ J P T x k *ᵥ (∑ a, coef R x c a • ratV (F := F) R (F0 P a)) =
    ∑ a, coef R x c a • ratV (F := F) R (F0 P a)
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_smul, unitriangularColumnEichlerMatrix_initialVectors x hσ hJ hP]
  by_cases ha : a = k
  · subst ha
    have : coef R x c a = 0 := by simp [coef, not_lt.2 hck]
    simp [this]
  · simp [ha]
end GlobalTheory.UnitriSection
