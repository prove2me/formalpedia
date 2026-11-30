-- Prove2me | solution 1 for Lean4LPD.PauliString.coeffVec_sub_truncOp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:47:24.691694+00:00
-- url     : https://prove2.me/submissions/8068995d-f87a-413d-9eda-736d86f1eeac

module
public import Definitions.hex_fb.hex_50.Def_LeanPool_LowWeightPauliDynamics_Pauli_Truncate
public import Definitions.hex_5a.hex_ce.Def_LeanPool_LowWeightPauliDynamics_Pauli_Discard
public import Theorems.hex_9f.hex_ff.Thm_Lean4LPD_PauliString_sub_truncOp

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Finset
open Lean4LPD.PauliString
variable {n : ℕ}
namespace Lean4LPD.PauliString
theorem _root_.solution (S : Finset (PauliIndex n))
    (O : Matrix (Bits n) (Bits n) ℂ) :
    coeffVec (O - truncOp S O) = restr Sᶜ (coeffVec O) := by
  rw [sub_truncOp, coeffVec_truncOp]
end Lean4LPD.PauliString
