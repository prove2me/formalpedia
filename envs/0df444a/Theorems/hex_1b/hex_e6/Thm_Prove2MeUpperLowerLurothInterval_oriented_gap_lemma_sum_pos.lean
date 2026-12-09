-- Prove2me | Theorems.hex_1b.hex_e6.Thm_Prove2MeUpperLowerLurothInterval_oriented_gap_lemma_sum_pos
-- name    : Prove2MeUpperLowerLurothInterval.oriented_gap_lemma_sum_pos
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T11:37:10.337162+00:00
-- url     : https://prove2.me/theorems/1be6e828-34e5-5fe8-a3fd-93bb10356343
-- title:
--   Oriented gap lemma for sumsets of compact sets with positive lateral thickness
-- statement:
--   Oriented gap lemma for sumsets: if compact sets $C, D \subseteq \mathbb{R}$ admit gap presentations with positive lateral thicknesses $\ell_C, r_C, \ell_D, r_D > 0$ satisfying $\ell_C \ell_D \ge 1$ and $r_C r_D \ge 1$, their hulls $C$ and $t - D$ overlap, and neither is contained in a bounded gap of the other, then $t \in C + D$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 1)

import Mathlib
import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.oriented_gap_lemma_sum_pos (C D : Set ℝ) (ℓC rC ℓD rD t : ℝ) (hC_comp : IsCompact C) (hD_comp : IsCompact D) (hC : GapPresentation C ℓC rC) (hD : GapPresentation D ℓD rD) (h_inter : max hC.lo (t - hD.hi) ≤ min hC.hi (t - hD.lo)) (h_no_contain_C : ∀ n, ¬ (hC.hi ≤ t - (hD.gaps n).1 ∧ t - (hD.gaps n).2 ≤ hC.lo)) (h_no_contain_D : ∀ n, ¬ (t - hD.lo ≤ (hC.gaps n).2 ∧ (hC.gaps n).1 ≤ t - hD.hi)) (hℓ_pos : 0 < ℓC ∧ 0 < ℓD) (hr_pos : 0 < rC ∧ 0 < rD) (hℓ : 1 ≤ ℓC * ℓD) (hr : 1 ≤ rC * rD) : t ∈ setSum C D := by sorry
