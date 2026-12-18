-- Prove2me | Theorems.hex_16.hex_ba.Thm_InterviewSched_lemma_3
-- name    : InterviewSched.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:30.686095+00:00
-- url     : https://prove2.me/theorems/16ba1aa4-af3f-527e-898f-0a88a14c7886
-- title:
--   Lemma 3 — Algorithm 1 from the empty matching (and empty Z) terminates and outputs a matching that is interim stable given its final interview set.
-- statement:
--   Lemma 3 (arXiv:2602.20358v2, p. 9). When Algorithm 1 is given an instance and the empty initial matching, it terminates and outputs an interim-stable matching: for every instance and every realization, the run from the empty start stops within `2nm + m` iterations and its output is interim stable given its final interview set.
--
--   Differences from the source:
--   - encoding: "terminates" → Terminates: the run from the empty start has stopped after 2nm + m iterations (and T ≤ 2nm + m); reason: every iteration adds a new interview, a new rejection, or matches an unmatched position; an explicit bound is a stronger form of termination
-- source:
--   arXiv:2602.20358v2, Lemma 3, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 3 (arXiv:2602.20358v2, p. 9). When Algorithm 1 is given an instance and the empty initial
matching, it terminates and outputs an interim-stable matching: for every instance and every
realization, the run from the empty start stops within `2nm + m` iterations and its output is
interim stable given its final interview set. -/
theorem lemma_3 {n m : ℕ} (I : Instance n m) (ω : ValueTable n m) :
    Terminates I ω State.empty ∧ alg1T I ω ≤ fuel1 n m ∧
      IsInterimStable I ω (alg1 I ω).Z (alg1 I ω).μ := by sorry

end InterviewSched
