-- Prove2me | Theorems.hex_2d.hex_96.Thm_MFHeisGibbs_zero_temperature_angular_heat
-- name    : MFHeisGibbs.zero_temperature_angular_heat
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T06:58:05.227005+00:00
-- url     : https://prove2.me/theorems/2d960b57-d6f7-5587-92f9-c4432c680eef
-- title:
--   Trace-norm decay of nonzero angular modes of the Heisenberg heat flow
-- statement:
--   Let $X$ be a density matrix on $n$ qubits and write $X=\sum_{j=0}^n X_j$, with $C_{\rm ad}X_j=j(j+1)X_j$. At dimensionless time $u\ge n$, the nonconstant part of the angular heat evolution obeys
--   $$\frac12\left\|\sum_{j=1}^n e^{-j(j+1)u/(2n)} X_j\right\|_1\le 4e^{-u/n}.$$
--   This form of the heat estimate applies in particular to the angular decomposition of a state on the symmetric ground multiplet.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, https://arxiv.org/abs/2610.06818, argument for Theorem 3, Eqs. (109)–(111); use equation numbering to identify the result across versions.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
open Matrix

namespace MFHeisGibbs

theorem zero_temperature_angular_heat : ∀ (n : ℕ+) (u : ℝ), (n:ℝ) ≤ u → ∀ X : Op n, IsState X →
    ∀ p : Fin ((n:ℕ)+1) → Op n, (∑ j, p j) = X →
      (∀ j, Cad n (p j) = ((j.val:ℂ)*(j.val+1)) • p j) →
      (1/2:ℝ) * WildeQIT.traceNorm (∑ j : Fin (n:ℕ),
        (Real.exp (-(j.val+1:ℝ)*(j.val+2)*u/(2*n)) : ℂ) • p j.succ) ≤ 4*Real.exp (-u/n) := by sorry

end MFHeisGibbs
