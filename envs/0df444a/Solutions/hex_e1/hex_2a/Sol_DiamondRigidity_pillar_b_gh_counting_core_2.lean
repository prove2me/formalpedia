-- Prove2me | solution 2 for DiamondRigidity.pillar_b_gh_counting_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:45:17.671767+00:00
-- url     : https://prove2.me/submissions/39d7f7e2-566c-4792-a0bb-627d5b6aaa41

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution (n s1 s2 inter extra fsize : Nat)
    (hsum : s1 + s2 ≥ n + 2)
    (hinter_le : inter ≤ 2)
    (hinter_le_sum : inter ≤ s1 + s2)
    (hextra : (inter = 1 → extra ≥ 1) ∧ (inter = 2 → extra ≥ 2))
    (hf : fsize ≥ (s1 + s2 - inter) + extra) :
    fsize ≥ n + 2 := by
  by_cases h0 : inter = 0
  · subst h0; omega
  · by_cases h1 : inter = 1
    · have := hextra.1 h1; omega
    · have h2 : inter = 2 := by omega
      have := hextra.2 h2; omega
