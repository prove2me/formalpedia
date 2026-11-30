-- Prove2me | Theorems.hex_31.hex_0c.Thm_actuarial_f_lpi_lower_bound
-- name    : actuarial_f_lpi_lower_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-26T20:05:51.572444+00:00
-- url     : https://prove2.me/theorems/310c2008-ffa1-4096-beaf-c54a19f7cc6d
-- title:
--   Lpi lower bound
-- statement:
--   The applied annual limited price increase cannot fall below the contractual floor when that floor does not exceed the cap.
--
--   The defining or asserted relationship is:
--
--   $$
--   f\le c\Longrightarrow f\le\ell(f,c,\pi)
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapters 10 and 11 (contingent pensions and valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow §13.3.1, defined benefit pension plans begins at p. 204; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ff.hex_a3.Def_actuarial_f_lpiRate

open ActuarialUnderpinsF

theorem actuarial_f_lpi_lower_bound (floor cap x : ℝ) (hfc : floor ≤ cap) :
    floor ≤ lpiRate floor cap x := by sorry
