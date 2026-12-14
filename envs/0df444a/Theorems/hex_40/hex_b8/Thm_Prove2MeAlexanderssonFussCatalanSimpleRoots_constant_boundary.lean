-- Prove2me | Theorems.hex_40.hex_b8.Thm_Prove2MeAlexanderssonFussCatalanSimpleRoots_constant_boundary
-- name    : Prove2MeAlexanderssonFussCatalanSimpleRoots.constant_boundary
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:24:49.58214+00:00
-- url     : https://prove2.me/theorems/40b87a1e-42ed-560d-b061-854153575750
-- title:
--   The peak count equal to n gives the positive constant
-- statement:
--   For m,n≥1, the enumerator with n NE patterns is the positive constant binomial(mn+1,n)/(mn+1). [Original source](https://www.symmetricfunctions.com/realRootedOpenProblems.htm) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-fuss-catalan/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-fuss-catalan/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/FussRoots.lean)
-- source:
--   Per Alexandersson, refined Fuss–Catalan question and the later exact simple-root count, https://www.symmetricfunctions.com/realRootedOpenProblems.htm

import Definitions.hex_5b.hex_eb.Def_Prove2MeAlexanderssonFussCatalanSimpleRoots

open Prove2MeAlexanderssonFussCatalanSimpleRoots

open scoped BigOperators

theorem Prove2MeAlexanderssonFussCatalanSimpleRoots.constant_boundary (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    enumerator m n n = Polynomial.C (((m*n+1).choose n : ℝ)/(m*n+1)) := by sorry
