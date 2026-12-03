-- Prove2me | solution 1 for IQCAlg.ConvexIQC.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:56.333274+00:00
-- url     : https://prove2.me/submissions/4b5d9f06-e6dc-4c33-93f7-538e31894d1a

import Mathlib
import Theorems.hex_1d.hex_34.Thm_IQCAlg_ConvexIQC_lemma_10

set_option autoImplicit false
open scoped InnerProductSpace
open IQCAlg.ConvexIQC

theorem solution {d : ℕ} (f : E d → ℝ) (m L : ℝ) (hf : InSmL f m L) (ys : E d) :
    ∀ (y : ℕ → E d) (k : ℕ),
      0 ≤ sTerm f m L y ys 0 + ∑ t ∈ Finset.range k, pTerm f m L y ys t := by
  intro y k
  have h := IQCAlg.ConvexIQC.lemma_10 f m L hf ys 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) y k
  simpa only [one_pow, inv_one, one_mul, wTerm, pTerm, one_smul] using h
