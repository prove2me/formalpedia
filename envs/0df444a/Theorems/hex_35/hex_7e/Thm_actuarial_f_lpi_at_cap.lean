-- Prove2me | Theorems.hex_35.hex_7e.Thm_actuarial_f_lpi_at_cap
-- name    : actuarial_f_lpi_at_cap
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-26T20:06:33.738395+00:00
-- url     : https://prove2.me/theorems/357ec00a-8740-44e0-bc61-06d2e7071828
-- title:
--   Lpi at cap
-- statement:
--   Price change above the cap triggers the contractual upper annual rate.
--
--   The defining or asserted relationship is:
--
--   $$
--   f\le c\le\pi\Longrightarrow\ell(f,c,\pi)=c
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapters 10 and 11 (contingent pensions and valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow §13.3.1, defined benefit pension plans begins at p. 204; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ff.hex_a3.Def_actuarial_f_lpiRate

open ActuarialUnderpinsF

theorem actuarial_f_lpi_at_cap (floor cap x : ℝ)
    (hfc : floor ≤ cap) (hx : cap ≤ x) :
    lpiRate floor cap x = cap := by sorry
