-- Prove2me | Theorems.hex_07.hex_13.Thm_Miyadera2026_matA_cube
-- name    : Miyadera2026.matA_cube
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:32:12.245224+00:00
-- url     : https://prove2.me/theorems/0713a489-34b0-5410-8801-92324a4115ba
-- title:
--   Lemma 3.1: A has order three
-- statement:
--   For $A=\begin{pmatrix}-1&-1\\1&0\end{pmatrix}$: $A^2=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}$, $A^3=I$, and the characteristic polynomial of $A$ is $X^2+X+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 3.1

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem matA_cube :
    matA ^ 2 = !![0, 1; -1, -1] ∧ matA ^ 3 = 1 ∧
      matA.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by sorry

end Miyadera2026
