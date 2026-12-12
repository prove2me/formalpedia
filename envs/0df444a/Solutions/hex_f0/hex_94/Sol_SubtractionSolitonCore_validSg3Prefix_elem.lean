-- Prove2me | solution 1 for SubtractionSolitonCore.validSg3Prefix_elem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:56:53.271901+00:00
-- url     : https://prove2.me/submissions/38eb2657-8b21-42b9-b073-94a1811190df

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (b c : Nat) (tab : List Nat) (M : Nat)
    (h : validSg3Prefix b c tab M = true) :
    ∀ n, n < M → validSg3Entry b c tab n = true := by
  induction M with
  | zero => intro n hn; omega
  | succ M ih =>
    intro n hn
    simp only [validSg3Prefix, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | h1
    · exact ih h.2 n h1
    · subst h1; exact h.1
