-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.strLo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:34:00.81633+00:00
-- url     : https://prove2.me/submissions/c5281788-cc4a-4eb3-a1bb-0c41e6e2ac0f

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
namespace GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
section mono
variable {w : Matrix (Fin N) (Fin N) K} {σ : Equiv.Perm (Fin N)} {d : Fin N → K}
end mono
private theorem strLo_mul_of_blockTriangular_toDual {A x : Matrix (Fin N) (Fin N) K}
    (hA : A.BlockTriangular OrderDual.toDual) (hx : StrLo x) : StrLo (A * x) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge i l with h | h
  · rw [hA (OrderDual.toDual_lt_toDual.mpr h), zero_mul]
  · rw [hx l j (h.trans hij), mul_zero]
private theorem strLo_mul_blockTriangular_toDual {B x : Matrix (Fin N) (Fin N) K}
    (hB : B.BlockTriangular OrderDual.toDual) (hx : StrLo x) : StrLo (x * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k j with h | h
  · rw [hB (OrderDual.toDual_lt_toDual.mpr h), mul_zero]
  · rw [hx i k (hij.trans h), zero_mul]
end GlobalTheory.LoopV.Cell
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution {A B x : Matrix (Fin N) (Fin N) K} (hA : A.BlockTriangular OrderDual.toDual)
    (hB : B.BlockTriangular OrderDual.toDual) (hx : StrLo x) : StrLo (A * x * B) := strLo_mul_blockTriangular_toDual hB (strLo_mul_of_blockTriangular_toDual hA hx)
end GlobalTheory.LoopV.Cell
