-- Prove2me | Theorems.hex_17.hex_cf.Thm_MindUpload_NeuroCore_equalRetainedCoverage_iff_gcdGrid
-- name    : MindUpload.NeuroCore.equalRetainedCoverage_iff_gcdGrid
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T08:38:33.421244+00:00
-- url     : https://prove2.me/theorems/17cfef47-7d90-5142-866e-ddc4e8ef55fd
-- title:
--   The exact grid of equal decision coverage attainable by withholding predictions
-- statement:
--   Two test groups have positive fixed numbers of windows $N_A,N_B$ and recorded decisions on $D_A\le N_A$ and $D_B\le N_B$ windows. Coverage means the number of decisions divided by the total number of test windows, including abstentions. An audit may withhold some existing decisions in each group, but cannot add decisions or remove windows from either denominator. The audit retains integer counts $x_A,x_B$.
--
--   Let $g=\gcd(N_A,N_B)$, $a=N_A/g$, and $b=N_B/g$. Prove that the count pair is feasible and gives exactly equal coverage if and only if it is of the form
--   $$
--   (x_A,x_B)=(ma,mb),\qquad
--   0\le m\le\min\left(\left\lfloor D_A/a\right\rfloor,\left\lfloor D_B/b\right\rfloor\right).
--   $$
--   Every such pair has common coverage $m/g$. For example, with 12 and 18 windows and 8 and 11 available decisions, the highest exact common coverage is $1/2$, not $11/18$. The formal equality uses cross-products and explicitly includes $m\le g$, which follows from the decision limits. This is a finite feasibility check based only on counts; obtaining a given coverage does not control accuracy or correct for selection bias.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Data.Nat.GCD.Basic

namespace MindUpload.NeuroCore

theorem equalRetainedCoverage_iff_gcdGrid
    (nA nB dA dB xA xB : ℕ) (hA : 0 < nA) (hB : 0 < nB)
    (hdA : dA ≤ nA) (hdB : dB ≤ nB) :
    let g := nA.gcd nB
    let a := nA / g
    let b := nB / g
    (xA ≤ dA ∧ xB ≤ dB ∧ xA * nB = xB * nA) ↔
      ∃ m : ℕ, m ≤ g ∧ m ≤ min (dA / a) (dB / b) ∧ xA = m * a ∧ xB = m * b := by sorry
end MindUpload.NeuroCore
