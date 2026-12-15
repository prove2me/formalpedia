-- Prove2me | Theorems.hex_48.hex_5d.Thm_HadamardTransform_hadamardN_mul_self
-- name    : HadamardTransform.hadamardN_mul_self
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:43:59.750642+00:00
-- url     : https://prove2.me/theorems/485d383d-3ae0-5179-8fd6-2c58dd81efc9
-- title:
--   The n-fold Hadamard transform is an involution
-- statement:
--   **The $n$-fold Hadamard transform is an involution.** With $H^{\otimes n}$ the matrix whose
--   $(j,i)$ entry is $2^{-n/2}(-1)^{\,i\cdot j}$,
--
--   $$H^{\otimes n} H^{\otimes n} = I.$$
--
--   Applying the transform twice returns the original state; equivalently, the transform is its own
--   inverse, so the $X$ basis and the computational basis are related by an involution. Every argument
--   that measures a register in the $X$ basis by conjugating with $H^{\otimes n}$ and measuring in the
--   computational basis relies on this.
--
--   **Formalization Note** `hadamardN n` is the paper-level definition of $H^{\otimes n}$ indexed by
--   `Qubits n = Fin n → Bool`, with the coefficient written $(1/\sqrt 2)^n$.
-- source:
--   Derived statements, proved here. Basic properties of the n-fold Hadamard transform of the definitions library, for which no theorems existed: character orthogonality on the Boolean cube, and that the transform is an involution, Hermitian and unitary. Needed wherever an X-basis measurement is expressed as a computational-basis measurement of the Hadamard-conjugated state, as in de Wolf p.26 (2.1) and Childs p.133 (26.2).

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates

open QAlgorithms

open scoped Matrix

namespace HadamardTransform

theorem hadamardN_mul_self (n : ℕ) : hadamardN n * hadamardN n = 1 := by sorry

end HadamardTransform
