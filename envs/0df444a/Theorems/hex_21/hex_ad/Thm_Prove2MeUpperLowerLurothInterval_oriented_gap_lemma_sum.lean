-- Prove2me | Theorems.hex_21.hex_ad.Thm_Prove2MeUpperLowerLurothInterval_oriented_gap_lemma_sum
-- name    : Prove2MeUpperLowerLurothInterval.oriented_gap_lemma_sum
-- status  : Disproved
-- author  : @もち
-- created : 2026-12-09T10:50:34.01641+00:00
-- url     : https://prove2.me/theorems/21add2ad-59f2-530e-b79a-594f133c1de4
-- title:
--   Oriented gap lemma for Minkowski sums of compact sets
-- statement:
--   For compact sets $C, D \subset \mathbb{R}$ with gap presentations satisfying $\ell_C \ell_D \ge 1$, $r_C r_D \ge 1$, intersecting hulls under $t - D$, and no containment in a bounded gap of the other, $t \in C + D$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 1, Oriented Gap Lemma)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.oriented_gap_lemma_sum (C D : Set ℝ) (ℓC rC ℓD rD t : ℝ) (hC_comp : IsCompact C) (hD_comp : IsCompact D) (hC : GapPresentation C ℓC rC) (hD : GapPresentation D ℓD rD) (h_inter : max hC.lo (t - hD.hi) ≤ min hC.hi (t - hD.lo)) (h_no_contain_C : ∀ n, ¬ (hC.hi ≤ t - (hD.gaps n).1 ∧ t - (hD.gaps n).2 ≤ hC.lo)) (h_no_contain_D : ∀ n, ¬ (t - hD.lo ≤ (hC.gaps n).2 ∧ (hC.gaps n).1 ≤ t - hD.hi)) (hℓ : 1 ≤ ℓC * ℓD) (hr : 1 ≤ rC * rD) : t ∈ setSum C D := by sorry
