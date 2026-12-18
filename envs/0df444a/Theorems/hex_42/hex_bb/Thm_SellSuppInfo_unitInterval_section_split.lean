-- Prove2me | Theorems.hex_42.hex_bb.Thm_SellSuppInfo_unitInterval_section_split
-- name    : SellSuppInfo.unitInterval_section_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:05:00.682146+00:00
-- url     : https://prove2.me/theorems/42bbac7d-f0cf-54eb-8b76-c78ec0d27704
-- title:
--   Splitting a measurable message section at prescribed mass
-- statement:
--   For a measurable section $s\subseteq[0,1]$ and any real $0\le r\le\lambda(s)$ there is a measurable subset $$t\subseteq s,\qquad \lambda(t)=r.$$ This permits a broker to split each section of a common refinement in prescribed proportions.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, proof of Lemma 1, p. 33, and proof of Lemma 3, p. 41 (atomlessness applied to message sections).

import Mathlib
open MeasureTheory

theorem SellSuppInfo.unitInterval_section_split (s : Set unitInterval) (hs : MeasurableSet s) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ volume.real s) : ∃ t ⊆ s, MeasurableSet t ∧ volume.real t = r := by sorry
