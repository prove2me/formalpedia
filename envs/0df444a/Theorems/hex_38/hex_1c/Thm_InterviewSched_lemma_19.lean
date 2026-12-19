-- Prove2me | Theorems.hex_38.hex_1c.Thm_InterviewSched_lemma_19
-- name    : InterviewSched.lemma_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:17.59575+00:00
-- url     : https://prove2.me/theorems/381c98a2-4adc-528a-a08b-10b86086424c
-- title:
--   Lemma 19 — If the position picked at line 4 has not interviewed ai∗ and holds an applicant with whom it mutually interim-likes, it rejects ai∗ without an…
-- statement:
--   Lemma 19 (arXiv:2602.20358v2, p. 22). Positions view applicants as ex-ante equivalent. If in iteration `t` the selected pair `(a_{i∗}, p_{j∗})` has not interviewed (w.r.t. the interview set when the pair is picked, `Z_{t-1}`) and `p_{j∗}` is matched to an applicant with whom it interim likes each other, then iteration `t` is a rejection of `a_{i∗}` by `p_{j∗}` without an interview.
--
--   Differences from the source:
--   - reading: "(ai∗, pj∗) ∉ Zt" → (a_{i∗}, p_{j∗}) ∉ Z_{t−1}, the interview set when the pair is picked in iteration t; reason: the proof compares µ(p_{j∗}) and a_{i∗} in the state before line 5
--   - encoding: "pj∗ will reject ai∗ without conducting an interview" → iteration t has outcome Act.rejectNoInterview (Z unchanged, (i∗, j∗) added to the rejections); reason: the event label of line 10 for an un-interviewed pair
-- source:
--   arXiv:2602.20358v2, Lemma 19, p. 22 (PDF 22)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 19 (p. 22). Positions view applicants as ex-ante equivalent. If in iteration `t` the
selected pair `(a_{i∗}, p_{j∗})` has not interviewed (w.r.t. the interview set when the pair is
picked, `Z_{t-1}`) and `p_{j∗}` is matched to an applicant with whom it interim likes each other,
then iteration `t` is a rejection of `a_{i∗}` by `p_{j∗}` without an interview. -/
theorem lemma_19 {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (e : StepInfo n m) (a : Fin n) (he : alg1Info I ω t = some e)
    (hZ : (e.app, e.pos) ∉ (alg1Trace I ω (t - 1)).Z)
    (hmatch : partner (alg1Trace I ω (t - 1)).μ e.pos = some a)
    (hlike : LikeEachOther I ω (alg1Trace I ω (t - 1)).Z a e.pos) :
    e.act = Act.rejectNoInterview := by sorry

end InterviewSched
