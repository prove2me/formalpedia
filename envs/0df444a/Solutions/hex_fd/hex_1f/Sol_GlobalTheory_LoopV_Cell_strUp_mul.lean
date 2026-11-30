-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.strUp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:33:19.110249+00:00
-- url     : https://prove2.me/submissions/05490e2b-01f1-444e-ab08-3b6d9657e801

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
private theorem strUp_mul_of_blockTriangular {A x : Matrix (Fin N) (Fin N) K} (hA : A.BlockTriangular id)
    (hx : StrUp x) : StrUp (A * x) := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l i with h | h
  · rw [hA h, zero_mul]
  · rw [hx l j (hji.trans h), mul_zero]
private theorem strUp_mul_blockTriangular {B x : Matrix (Fin N) (Fin N) K} (hB : B.BlockTriangular id)
    (hx : StrUp x) : StrUp (x * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge j k with h | h
  · rw [hB h, mul_zero]
  · rw [hx i k (h.trans hji), zero_mul]
end GlobalTheory.LoopV.Cell
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution {A B x : Matrix (Fin N) (Fin N) K} (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (hx : StrUp x) : StrUp (A * x * B) := strUp_mul_blockTriangular hB (strUp_mul_of_blockTriangular hA hx)
end GlobalTheory.LoopV.Cell
