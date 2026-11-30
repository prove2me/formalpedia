-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.pXp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:29.816224+00:00
-- url     : https://prove2.me/submissions/47c8b6d0-240d-4b80-9e77-860e81b2ea2d

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_b1.hex_15.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_p_E
import Theorems.hex_10.hex_e7.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_E_p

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
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (M : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C)
    (i j : {j // j ∈ Bk E r}) : p i * X E r M * p j = M i j • E i j := by
  simp only [X, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, p_E hp hE, E_p hp hE,
    ite_mul, zero_mul, Subtype.val_inj]
  simp [smul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
end LateralTheory.DivDb.UnitFactorizationTheorem
