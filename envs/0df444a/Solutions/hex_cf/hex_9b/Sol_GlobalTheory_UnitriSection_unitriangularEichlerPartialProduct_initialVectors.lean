-- Prove2me | solution 1 for GlobalTheory.UnitriSection.unitriangularEichlerPartialProduct_initialVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:23:53.22494+00:00
-- url     : https://prove2.me/submissions/19a5cb59-e978-49c4-9c68-f009f3e7d02d

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_64.hex_3d.Thm_GlobalTheory_UnitriSection_Pm_zero
import Theorems.hex_c5.hex_bf.Thm_GlobalTheory_UnitriSection_Pm_succ
import Theorems.hex_69.hex_53.Thm_GlobalTheory_UnitriSection_unitriangularColumnEichlerMatrix_initialVectors
import Theorems.hex_c7.hex_bf.Thm_GlobalTheory_UnitriSection_Mb_fix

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
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (k : ℕ) (c : Fin (r + 1)) :
    Pm R σ J P T x k *ᵥ ratV (F := F) R (F0 P c) =
      ratV (F := F) R (F0 P c) + (if c.val < k then yv R P x c else 0) := by
  induction k with
  | zero => simp [Pm_zero]
  | succ k ih =>
    rw [Pm_succ, ← Matrix.mulVec_mulVec, ih]
    by_cases hk : k < r + 1
    · rw [dif_pos hk, Matrix.mulVec_add, unitriangularColumnEichlerMatrix_initialVectors x hσ hJ hP]
      by_cases hck : c.val < k
      · have hne : c ≠ ⟨k, hk⟩ := fun h => by rw [h] at hck; exact lt_irrefl _ hck
        rw [if_pos hck, Mb_fix x hσ hJ hP _ _ (by rw [Fin.le_iff_val_le_val]; simp only [Fin.val_mk]; omega),
          if_pos (by omega : c.val < k + 1), if_neg hne, add_zero]
      · rw [if_neg hck, Matrix.mulVec_zero, add_zero]
        by_cases hce : c.val = k
        · have hc : c = ⟨k, hk⟩ := Fin.ext hce
          rw [if_pos hc, if_pos (by omega : c.val < k + 1), hc]
        · have hne : c ≠ ⟨k, hk⟩ := fun h => hce (by rw [h])
          rw [if_neg hne, if_neg (by omega : ¬ c.val < k + 1)]
    · have := c.isLt
      rw [dif_neg hk, Matrix.one_mulVec, if_pos (by omega : c.val < k), if_pos (by omega : c.val < k + 1)]
end GlobalTheory.UnitriSection
