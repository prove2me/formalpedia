-- Prove2me | solution 1 for DiamondRigidity.pillar_b_gh_counting_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:40:35.944532+00:00
-- url     : https://prove2.me/submissions/3b28d79d-9fca-47dd-9c1a-d517a4e4fa55

theorem solution (n s1 s2 inter extra fsize : Nat)
    (hsum : s1 + s2 ≥ n + 2)
    (hinter_le : inter ≤ 2)
    (hinter_le_sum : inter ≤ s1 + s2)
    (hextra : (inter = 1 → extra ≥ 1) ∧ (inter = 2 → extra ≥ 2))
    (hf : fsize ≥ (s1 + s2 - inter) + extra) :
    fsize ≥ n + 2 := by omega
