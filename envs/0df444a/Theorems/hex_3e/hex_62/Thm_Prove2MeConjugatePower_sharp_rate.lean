-- Prove2me | Theorems.hex_3e.hex_62.Thm_Prove2MeConjugatePower_sharp_rate
-- name    : Prove2MeConjugatePower.sharp_rate
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-02T05:04:00.549989+00:00
-- url     : https://prove2.me/theorems/3e62dfa5-2a8d-5661-acf4-b7496d3fa302
-- title:
--   Sharp leading term with an order n⁻² error
-- statement:
--   There are a positive constant C and an integer N at least two such that for every n ≥ N the absolute difference between the total-variation distance and exp(−1)/(n−1) is at most C/n². [Sharp-rate proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/feray-conjugate-power-word/SHARP-RATE.md)
-- source:
--   Valentin Féray, Words in random permutations, Oberwolfach Report 2/2026, Problem 5, pp. 146–147, https://ems.press/content/serial-article-files/53596?nt=1#page=66 Sharp-rate strengthening from the linked repository proof.

import Definitions.hex_a0.hex_75.Def_Prove2MeConjugatePower

open Prove2MeConjugatePower

open scoped BigOperators

theorem Prove2MeConjugatePower.sharp_rate :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 := by sorry
