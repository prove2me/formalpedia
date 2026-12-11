-- Prove2me | solution 1 for Airr_911T00.hyp_path_dual_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:50:02.738074+00:00
-- url     : https://prove2.me/submissions/bf7e0233-d2f6-4510-b995-77dc1dbfc23d

theorem solution (w1 w2 i1 i2 : Nat)
    (hc : (w1 + w2) % 2 = 1 ∧ i1 = i2 ∨ w1 = w2 ∧ (i1 + i2) % 2 = 1)
    (ht : (w1 + w2) % 2 = 1 ∧ (i1 + i2) % 2 = 1) :
    ((w1 + i1) % 2 ≠ (w2 + i2) % 2) ∧ ((w1 + i1) % 2 = (w2 + i2) % 2) := by
  constructor
  · rcases hc with ⟨hw, hi⟩ | ⟨hw, hi⟩
    · subst hi; omega
    · subst hw; omega
  · omega
