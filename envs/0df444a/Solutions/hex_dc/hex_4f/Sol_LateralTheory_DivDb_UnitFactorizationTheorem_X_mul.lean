-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:48.045997+00:00
-- url     : https://prove2.me/submissions/a0c764a0-44e5-4f80-acbb-53bce5e6b041

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_8e.hex_d8.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_EE_same
import Theorems.hex_b9.hex_72.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_EE_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (M M' : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C) :
    X E r (M * M') = X E r M * X E r M' := by
  rw [X, X, X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  simp only [Matrix.mul_apply, Finset.sum_smul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_smul_comm, EE_same hE]
  · intro k _ hk
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [smul_mul_smul_comm, EE_ne hp hE i l (Ne.symm hk), smul_zero]
  · simp
end LateralTheory.DivDb.UnitFactorizationTheorem
