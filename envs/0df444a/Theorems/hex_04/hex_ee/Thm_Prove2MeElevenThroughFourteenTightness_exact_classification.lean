-- Prove2me | Theorems.hex_04.hex_ee.Thm_Prove2MeElevenThroughFourteenTightness_exact_classification
-- name    : Prove2MeElevenThroughFourteenTightness.exact_classification
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:56:41.673387+00:00
-- url     : https://prove2.me/theorems/04ee02fa-d593-502f-bbba-48a6d38ed46b
-- title:
--   The complete primitive equality lists at four sizes
-- statement:
--   With k=10, 11, 12 or 13 moving speeds and gcd one, loneliness is at most 1/(k+1) exactly for the consecutive set, or when k=13 for the set 1 through 11 together with 13 and 24. Every listed set has exact equality. [Original source](https://arxiv.org/abs/2604.23906) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-eleven-to-fourteen/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-eleven-to-fourteen/README.md)
-- source:
--   Sungkawichai and Trakulthongchai, Eleven, twelve, and thirteen lonely runners, §7.1, and the Goddyn–Wong fourteen-runner example, https://arxiv.org/abs/2604.23906

import Definitions.hex_11.hex_a8.Def_Prove2MeElevenThroughFourteenTightness

open Prove2MeElevenThroughFourteenTightness

open scoped BigOperators

theorem Prove2MeElevenThroughFourteenTightness.exact_classification (k : ℕ) (hl : 10 ≤ k) (hu : k ≤ 13) (v : Fin k → ℕ)
    (hv : Speeds v) (hp : Primitive v) :
    (loneliness v ≤ 1/((k : ℝ)+1) ↔ Listed v) ∧
    (Listed v → loneliness v=1/((k : ℝ)+1)) := by sorry
