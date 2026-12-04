-- Prove2me | Theorems.hex_19.hex_c3.Thm_NearlyOptimalListLabeling_proposition20
-- name    : NearlyOptimalListLabeling.proposition20
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T21:38:38.298462+00:00
-- url     : https://prove2.me/theorems/19c36f0f-cc3a-54be-a9e1-6c2c9a83d731
-- title:
--   Proposition 20 — telescoping the squared skews
-- statement:
--   Let $S_k$ be the sum of squared insertion skews over the windows at scale $k$, and let $R_k$ be the sum of products of the two skews in each adjacent odd–even window pair. For $0\le h<\ell\le k_{\max}$,
--   $$
--   S_h-S_\ell=2\sum_{k=h+1}^{\ell}R_k.
--   $$
--
--   A final window pair can contain an empty second window. The identity uses the same dyadic windows at all scales.
--
--   **Formalization note.** The identity is stated for Boolean direction streams, with one positive base width and $0\le h<\ell\le k_{\max}$. Exact dyadic widths preserve the split identity after integer rounding. The zero-based odd index denotes the second window in each paper pair, and an empty stream gives zero on both sides.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §6, p. 21. https://arxiv.org/pdf/2405.00807v1#page=22

import Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows

namespace NearlyOptimalListLabeling

theorem proposition20 (E : WindowExperiment) (hbase : 0 < E.base) {h l : ℕ}
    (hhl : h < l) (hl : l ≤ E.maxScale) :
    E.squaredSkews h - E.squaredSkews l = 2 * ∑ k ∈ Finset.Ioc h l, E.pairedSkews k := by sorry

end NearlyOptimalListLabeling
