-- Prove2me | Theorems.hex_0f.hex_e7.Thm_StationaryPhase_cubic_square_sum
-- name    : StationaryPhase.cubic_square_sum
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:35:10.201862+00:00
-- url     : https://prove2.me/theorems/0fe7ab36-1d9f-5010-98dd-f4458693803c
-- title:
--   An exact stationary-phase identity for a cubic modulo a square
-- statement:
--   Let $n$ be a positive integer coprime to $6$ and let $a$ be a unit modulo $n^2$. Write $e_m(t)=exp(2pi iwidetilde t/m)$ for the standard additive character on $mathbb Z/mmathbb Z$, with $widetilde t$ any integer representative. Then
--   $$
--   sum_{xmod n^2}e_{n^2}igl(a(x^3-3x)igr)
--   = nsum_{substack{vmod n^2\v^2=1}}e_{n^2}(-2av).
--   $$
--   This is the exact identity from *The stationary cubic root wave*, Lean handoff S1. Its general positive-modulus form follows the classical stationary-phase method for complete exponential sums. [Cochrane and Zheng, *Pure and mixed exponential sums* (1999), Section 1](https://doi.org/10.4064/aa-91-3-249-278)
-- source:
--   The stationary cubic root wave, exact identity (Lean handoff S1). Method: Cochrane and Zheng, Pure and mixed exponential sums, Acta Arith. 91 (1999), 249–278, Section 1, https://doi.org/10.4064/aa-91-3-249-278

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem StationaryPhase.cubic_square_sum {n : ℕ} [NeZero n] (a : ZMod (n * n)) (hn : n.Coprime 6) (ha : IsUnit a) :
    (∑ x : ZMod (n * n), ZMod.stdAddChar (a * (x ^ 3 - 3 * x))) =
      (n : ℂ) * ∑ v ∈ Finset.univ.filter (fun w : ZMod (n * n) => w ^ 2 = 1),
        ZMod.stdAddChar (a * (-2 * v)) := by sorry
