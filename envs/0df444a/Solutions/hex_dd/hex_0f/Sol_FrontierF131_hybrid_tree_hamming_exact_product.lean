-- Prove2me | solution 1 for FrontierF131.hybrid_tree_hamming_exact_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:49:28.578992+00:00
-- url     : https://prove2.me/submissions/a37b70b1-6736-4394-b579-11c18873ace1

theorem solution :
    let prod_q : Nat := 128 * 4 * 6
    let delta : Nat := 7 * (1 * 64 * 4 * 6) + 3 * (128 * 6) + 5 * (128 * 4)
    delta = 15616 ∧ (128 * 122 : Nat) = 15616 ∧ prod_q = 3072 := by
  decide
