-- Prove2me | Theorems.hex_24.hex_5d.Thm_MindUpload_CalibrationAudit_exactAffineTripletTolerance
-- name    : MindUpload.CalibrationAudit.exactAffineTripletTolerance
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T14:54:11.928084+00:00
-- url     : https://prove2.me/theorems/245d7975-b1ab-5a62-9b4d-77a392321a15
-- title:
--   Exact three-point certificates for a failed gain-and-offset calibration
-- statement:
--   The mind-upload.com research guide distinguishes fixed-model perturbations from refitting only specified quantities. Consider an idealized calibration audit: at strictly ordered scalar inputs $x_1<\cdots<x_n$, the recorded targets are $y_i$. Only a common real gain $g$ and offset $o$ are adjustable. Every target must be matched within the same maximum absolute error $\varepsilon\ge0$.
--
--   Prove that such an affine calibration exists if and only if every triple $i<j<k$ satisfies
--   $$
--   \left|(x_k-x_i)y_j-(x_k-x_j)y_i-(x_j-x_i)y_k\right|
--   \le 2\varepsilon(x_k-x_i).
--   $$
--   Thus, if the tolerance is impossible, three specific measurements suffice to certify failure. The absolute expression divided by $x_k-x_i$ is the discrepancy between the middle target and the linear interpolation of the two outer targets. When $n<3$, the triple condition is vacuous. For example, the three targets $(0,2,0)$ at inputs $(0,1,3)$ cannot be fitted with tolerance less than $1$.
--
--   This is a synthetic extension of the guide's calibration idea. The guide does not prescribe fitting an offset for any specific published circuit. The result requires an unconstrained real gain and offset and a common absolute tolerance; it does not give a neural prediction or validate generalization to new inputs.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic

namespace MindUpload.CalibrationAudit

theorem exactAffineTripletTolerance (n : ℕ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (ε : ℝ) (he : 0 ≤ ε) :
    (∃ g o : ℝ, ∀ i, |g*x i+o-y i| ≤ ε) ↔
    (∀ i j k : Fin n, i < j → j < k →
      |(x k-x i)*y j-(x k-x j)*y i-(x j-x i)*y k| ≤ 2*ε*(x k-x i)) := by sorry

end MindUpload.CalibrationAudit
