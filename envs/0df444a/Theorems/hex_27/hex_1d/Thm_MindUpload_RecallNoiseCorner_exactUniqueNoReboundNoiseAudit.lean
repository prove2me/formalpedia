-- Prove2me | Theorems.hex_27.hex_1d.Thm_MindUpload_RecallNoiseCorner_exactUniqueNoReboundNoiseAudit
-- name    : MindUpload.RecallNoiseCorner.exactUniqueNoReboundNoiseAudit
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T00:33:24.968151+00:00
-- url     : https://prove2.me/theorems/271d25e1-b088-5719-88d6-891d0dc83d26
-- title:
--   Exact error calibration from a structurally absent recall transition
-- statement:
--   ENGRAM motivates distinguishing what early and delayed recall measurements do and do not establish. Consider an idealized paired population in which the true binary state can remain unchanged or switch from recalled to not recalled; the reverse transition is ruled out as a model assumption. The fraction with true transition $(1,0)$ is $g\in[0,1]$. Each of the two recorded bits is independently flipped with the same unknown probability $e\in[0,1/2)$, also independent of the true pair. The retained summaries are the observed early-minus-late success-rate difference $d$ and the fraction $z$ whose observations are $(0,1)$.
--
--   The observation model gives $d=(1-2e)g$ and $z=e(1-e)(1-g)+e^2g$. Prove that a compatible parameter pair $(e,g)$ exists and is unique if and only if
--   $$
--   0\le d\le1,\qquad 0\le 4z\le(1-d)^2,\qquad d>0\ \text{or}\ 4z<1.
--   $$
--   The strict clause excludes the indistinguishable half-flip boundary when the observed gap is zero. Only the true transition fraction and common error rate are identified, not the relative proportions with unchanged true states. This is a synthetic population-level consistency problem about exact probabilities, not an assumption that human recall cannot rebound or a prescription for treating finite samples as exact.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.RecallNoiseCorner

def fits (d z : ℝ) (x : ℝ × ℝ) : Prop :=
  let e := x.1
  let g := x.2
  0 ≤ e ∧ e < 1/2 ∧ 0 ≤ g ∧ g ≤ 1 ∧
    d = (1-2*e)*g ∧ z = e*(1-e)*(1-g)+e^2*g

theorem exactUniqueNoReboundNoiseAudit (d z : ℝ) :
    (∃! x, fits d z x) ↔
    0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ z ∧ 4*z ≤ (1-d)^2 ∧ (0 < d ∨ 4*z < 1) := by sorry

end MindUpload.RecallNoiseCorner
