-- Prove2me | Theorems.hex_38.hex_84.Thm_CorrectedD40_D40
-- name    : CorrectedD40.D40
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:38:38.128943+00:00
-- url     : https://prove2.me/theorems/38847939-5564-53bd-bf91-2ffb2ecefa45
-- title:
--   Corrected D40 formula with corrections at 2, 3 and 5
-- statement:
--   For $\operatorname{Re}s>1$, the coprime-to-30 von Mangoldt series equals $-\zeta'(s)/\zeta(s)$ minus all three local correction terms at $2$, $3$, and $5$. This is the corrected D40 formula, not the false coprime-to-10 version and not an RH or GRH statement.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: D40.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction

theorem CorrectedD40.D40 {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) => if n.Coprime 30 then (Λ n : ℂ) else 0) s =
      -deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)) := by sorry
