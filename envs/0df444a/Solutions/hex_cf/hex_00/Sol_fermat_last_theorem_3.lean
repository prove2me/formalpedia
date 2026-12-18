-- Prove2me | solution 3 for fermat_last_theorem
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T05:37:07.860103+00:00
-- url     : https://prove2.me/submissions/79acade9-0249-4227-bf78-99b68b42b9e4

import Theorems.hex_2b.hex_c4.Thm_Beal_Conjecture__2bc4a6

theorem solution (n : ℕ) (hn : 3 ≤ n) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ n + b ^ n ≠ c ^ n := by
  have flt : FermatLastTheoremWith ℕ n := by
    apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
    intro a b c ha hb hc hg heq
    have h := Beal_Conjecture ha hb hc hn hn hn heq
    rw [hg] at h
    exact lt_irrefl 1 h
  exact flt a b c ha.ne' hb.ne' hc.ne'
