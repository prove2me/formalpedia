-- Prove2me | solution 1 for GMRDiversity.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:57:05.546124+00:00
-- url     : https://prove2.me/submissions/f500f8f4-f651-45d5-9cdc-9db264c6582b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b7.hex_6b.Def_GMRDiversity_value
import Theorems.hex_45.hex_fe.Thm_GMRDiversity_lemma_1
import Theorems.hex_ef.hex_f9.Thm_GMRDiversity_lemma_2

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive

theorem chk_theorem_3 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n w : ℕ, 2 ≤ n → 1 ≤ w → w ≤ n →
    (∃ π : LivePoolPolicy n w, π.RetainsQueried ∧
      ∃ T : ℕ, (T : ℝ) ≤ C * ((w : ℝ) + 2 ^ (n - w)) ∧ 2 / 3 ≤ value π T) ∧
    (∀ (π : LivePoolPolicy n w) (T : ℕ), 2 / 3 ≤ value π T →
      c * ((w : ℝ) + 2 ^ (n - w)) ≤ T) := by
  obtain ⟨c, hc, h1⟩ := lemma_1
  obtain ⟨C, hC, h2⟩ := lemma_2
  exact ⟨c, C, hc, hC, fun n w hn hw hwn => ⟨h2 n w hn hw hwn, h1 n w hn hw hwn⟩⟩

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_theorem_3 := @GMRDiversity.chk_theorem_3
