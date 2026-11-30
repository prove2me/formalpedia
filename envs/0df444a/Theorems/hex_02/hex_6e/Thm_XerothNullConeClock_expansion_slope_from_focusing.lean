-- Prove2me | Theorems.hex_02.hex_6e.Thm_XerothNullConeClock_expansion_slope_from_focusing
-- name    : XerothNullConeClock.expansion_slope_from_focusing
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:28:37.151046+00:00
-- url     : https://prove2.me/theorems/026eeaee-a475-58fb-8441-4fe2a5748713
-- title:
--   Classical expansion rate from the logarithmic focusing equation
-- statement:
--   On a regular expanding null generator, $p(v)>0$ is the affine slope of the area radius and $Q(v)$ is the continuous shear density $v(\partial_v\bar q)^{AB}\partial_v\bar q_{AB}/8$. If $(\log p)'= -Q$ on the area interval $[a,b]$, then $p(b)=p(a)\exp(-\int_a^b Q)$. The identification of $Q$ with shear is geometric input. The formal result starts from the scalar differential equation.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Section 3.2, p. 16, Eq. (3.26a–c), https://arxiv.org/html/2611.34924v1#S3.E26

import Mathlib

open Set MeasureTheory

theorem XerothNullConeClock.expansion_slope_from_focusing (a b : ℝ) (hab : a ≤ b) (p Q : ℝ → ℝ)
    (hp : ∀ v ∈ Icc a b, 0 < p v)
    (hQ : ContinuousOn Q (Icc a b))
    (hd : ∀ v ∈ Icc a b, HasDerivAt (fun w => Real.log (p w)) (-Q v) v) :
    p b = p a * Real.exp (-(∫ v in a..b, Q v)) := by sorry
