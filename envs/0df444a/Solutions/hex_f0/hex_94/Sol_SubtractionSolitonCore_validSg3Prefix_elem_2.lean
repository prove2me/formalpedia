-- Prove2me | solution 2 for SubtractionSolitonCore.validSg3Prefix_elem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:57:07.924205+00:00
-- url     : https://prove2.me/submissions/90513d03-48f6-4612-8724-17105b5e7f09

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (b c : Nat) (tab : List Nat) (M : Nat)
    (h : validSg3Prefix b c tab M = true) :
    ∀ n, n < M → validSg3Entry b c tab n = true := by
  induction M with
  | zero => intro n hn; omega
  | succ M ih =>
    unfold validSg3Prefix at h
    have ⟨hlast, hrest⟩ : validSg3Entry b c tab M = true ∧ validSg3Prefix b c tab M = true := by
      cases h1 : validSg3Entry b c tab M <;> cases h2 : validSg3Prefix b c tab M <;> simp [h1, h2] at h ⊢
    intro n hn
    by_cases hlt : n < M
    · exact ih hrest n hlt
    · have heq : n = M := by omega
      subst heq
      exact hlast
