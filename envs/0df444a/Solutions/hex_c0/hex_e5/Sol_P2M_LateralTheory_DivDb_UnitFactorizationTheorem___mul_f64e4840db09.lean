-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_UnitFactorizationTheorem___mul_f64e4840db09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:34:12.28584+00:00
-- url     : https://prove2.me/submissions/b1594c53-a446-45c0-aad4-3a87ec67196f

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_e9.hex_99.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_idem
import Theorems.hex_dc.hex_4f.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_mul
import Theorems.hex_f7.hex_fb.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_X
import Theorems.hex_1a.hex_85.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_zT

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
    Ψ p E r (M * M') = Ψ p E r M * Ψ p E r M' := by
  simp only [Ψ, X_mul hp hE, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, zT_idem hp,
    zT_X hp hE, X_zT hp hE]
  abel
end LateralTheory.DivDb.UnitFactorizationTheorem
