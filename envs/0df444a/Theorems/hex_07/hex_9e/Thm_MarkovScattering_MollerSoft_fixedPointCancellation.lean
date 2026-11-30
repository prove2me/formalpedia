-- Prove2me | Theorems.hex_07.hex_9e.Thm_MarkovScattering_MollerSoft_fixedPointCancellation
-- name    : MarkovScattering.MollerSoft.fixedPointCancellation
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:20:53.827181+00:00
-- url     : https://prove2.me/theorems/079e90e9-7788-53ab-8c0b-863cdd40e6cb
-- title:
--   Common soft logarithm cancels at fixed hard kinematics
-- statement:
--   Let $N$ and $D$ be hard spin-difference and spin-average rates with $D≠0$. If their logarithmic increments are $BN$ and $BD$ with the same radiator $B$, the linear coefficient of their ratio vanishes.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/MarkovScattering/MollerSoftBin.lean#L13-L16

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem MarkovScattering.MollerSoft.fixedPointCancellation
    (N D B : ℝ) (hD : D ≠ 0) : B * N / D - N * (B * D) / D ^ 2 = 0 := by sorry
