-- Prove2me | Theorems.hex_3f.hex_ec.Thm_MindUploadSampling_single_pulse_age_robust_identification_iff
-- name    : MindUploadSampling.single_pulse_age_robust_identification_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T06:35:36.357465+00:00
-- url     : https://prove2.me/theorems/3fec00af-5821-56c4-ac3f-f3c74d895d94
-- title:
--   Exact age-identification threshold for one exponentially decaying pulse
-- statement:
--   In a one-pulse synthetic observation, let $D\ge1$ and let $j\in\{0,\ldots,D\}$ denote the number of steps since the pulse. Assume a known decay factor $0<\gamma<1$, an amplitude in $[a,b]$ with $0<a\le b$, a known or removed baseline, and a single terminal reading with additive error bounded in magnitude by $\varepsilon\ge0$. The admissible reading interval for age $j$ is
--   $$I_j=[a\gamma^j-\varepsilon,\ b\gamma^j+\varepsilon].$$
--
--   Prove that no two ages have a common admissible reading if and only if
--   $$2\varepsilon<(a-b\gamma)\gamma^{D-1}.$$
--
--   This condition separates ambiguity from amplitude uncertainty and ambiguity from measurement error in a single-pulse window. Equality does not suffice, because a reading shared by two closed intervals is ambiguous. The claim is for the idealized scalar one-pole observation, not for general biological calcium recordings, multiple pulses or an unknown decay.
-- source:
--   mind-upload.com Research guide, “Six experiments built from the literature,” item 2 (R03–R04) on synthetic voltage/calcium observations and downsampling, https://mind-upload.com/action.html . Model background: Friedrich, Zhou and Paninski (2017), Fast online deconvolution of calcium imaging data, equations (1)–(2), https://doi.org/10.1371/journal.pcbi.1005423 . The bounded-error single-pulse threshold is a specialization, not a quoted theorem or a claim for their Gaussian noise model.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MindUploadSampling
theorem single_pulse_age_robust_identification_iff
    (D : Nat) (hD : 0 < D) (a b γ ε : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hγ : 0 < γ) (hγ1 : γ < 1) (hε : 0 ≤ ε) :
    (∀ j k : Nat, j < k → k ≤ D →
      ¬ ∃ y : ℝ,
        (a * γ ^ j - ε ≤ y ∧ y ≤ b * γ ^ j + ε) ∧
        (a * γ ^ k - ε ≤ y ∧ y ≤ b * γ ^ k + ε)) ↔
    2 * ε < (a - b * γ) * γ ^ (D - 1) := by sorry
end MindUploadSampling
