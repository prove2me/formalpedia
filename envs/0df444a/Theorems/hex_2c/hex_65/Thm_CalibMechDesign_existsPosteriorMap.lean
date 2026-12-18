-- Prove2me | Theorems.hex_2c.hex_65.Thm_CalibMechDesign_existsPosteriorMap
-- name    : CalibMechDesign.existsPosteriorMap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:16.824773+00:00
-- url     : https://prove2.me/theorems/2c651068-80f6-5dfe-a144-54a55e69e3a7
-- title:
--   Existence of a measurable posterior for a finite state space
-- statement:
--   Let $p$ be a probability vector on a finite state space and let $\pi_\omega$ be a measurable signal of the uniform device at state $\omega$. Write $\tau$ for the unconditional signal law. There is a measurable simplex-valued map $T$ such that for every measurable signal event $B$,
--   $$\int_B T(s)(\omega)\,d\tau(s)=p(\omega)\lambda(\pi_\omega^{-1}(B)).$$
--
--   This supplies the posterior needed in the calibrated incentive constraints.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix B, p. 38, disintegration of the joint state and signal law before (B.2).

import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

open MeasureTheory CalibMechDesign Finset
open scoped ENNReal

theorem CalibMechDesign.existsPosteriorMap {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (π : Ω → unitInterval → X)
    (hπ : ∀ ω, Measurable (π ω)) : ∃ T, IsPosteriorMap p π T := by sorry
