-- Prove2me | Theorems.hex_18.hex_e2.Thm_MFHeisGibbs_zero_temperature_ground_dimension
-- name    : MFHeisGibbs.zero_temperature_ground_dimension
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T06:58:47.235186+00:00
-- url     : https://prove2.me/theorems/18e2da0c-59bc-55e3-a289-d5ce0ecb3b84
-- title:
--   Dimension of the mean-field Heisenberg symmetric ground multiplet
-- statement:
--   For $n\ge 2$ qubits, the orthogonal projector onto the ground energy space of the ferromagnetic mean-field Heisenberg Hamiltonian has trace $n+1$, the dimension of its maximal-spin multiplet.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, https://arxiv.org/abs/2610.06818, Theorem 3, maximal spin in (32) and the ground state clause of Theorem 3.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
open Matrix

namespace MFHeisGibbs

theorem zero_temperature_ground_dimension (n : ℕ) (hn : 2 ≤ n) : Matrix.trace (groundProj n) = (n : ℂ) + 1 := by sorry

end MFHeisGibbs
