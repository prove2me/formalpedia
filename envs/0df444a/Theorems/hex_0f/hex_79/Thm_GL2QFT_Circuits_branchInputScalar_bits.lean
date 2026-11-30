-- Prove2me | Theorems.hex_0f.hex_79.Thm_GL2QFT_Circuits_branchInputScalar_bits
-- name    : GL2QFT.Circuits.branchInputScalar_bits
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T07:35:00.374095+00:00
-- url     : https://prove2.me/theorems/0f79ad20-15dd-5fef-bb26-96459ceb5fda
-- title:
--   Binary literals for the repeated-root scalar
-- statement:
--   Determine the entire tagged bit string of the selected field scalar from the characteristic and the bits of the input. For odd characteristic $p$, its nonzero digit is $(p+1)/2$ exactly when the field input equals the single-digit encoding of the least positive inverse of $4$ modulo $p$. This inverse is $(p+1)/4$ or $(3p+1)/4$ according to $p$ modulo four. In all other cases the digit is $1$.
-- source:
--   Quantum Fourier transform toolbox, arXiv:2608.28573, repeated-root input phase. Elementary prime-field arithmetic and the polynomial-basis encoding of GL2QFT.FieldData.

import Definitions.hex_82.hex_06.Def_GL2QFT_Circuits_BranchInputOperands
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchInputOperands QAlgorithms

theorem GL2QFT.Circuits.branchInputScalar_bits (D : FieldData) (t : D.Fq) :
    let literal := fun n : ℕ => packNat (D.r+1) D.labW fun j => if j.val=1 then n else 0
    let quarter := if D.p % 4 = 3 then (D.p+1)/4 else (3*D.p+1)/4
    D.tagCode (.inl (scalar D t)) =
      if D.p ≠ 2 ∧ D.tagCode (.inl t) = literal quarter then literal ((D.p+1)/2) else literal 1 := by sorry
