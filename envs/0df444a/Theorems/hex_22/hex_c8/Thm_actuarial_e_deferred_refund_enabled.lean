-- Prove2me | Theorems.hex_22.hex_c8.Thm_actuarial_e_deferred_refund_enabled
-- name    : actuarial_e_deferred_refund_enabled
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-16T22:23:02.071524+00:00
-- url     : https://prove2.me/theorems/22c84446-d0f2-457f-a7a3-cab2965c800f
-- title:
--   Deferred rights with contribution alternative
-- statement:
--   Deferred rights with contribution alternative. Both amounts are shown so a scheme may independently decide if paying both is lawful. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   L_D(t;1)=P_{\text{exit}}G_t\mathcal{A}_t+C_t
--   $$
--
--   This is an open theorem statement; no formal proof is claimed. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 11, p. 423, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_8e.hex_e9.Def_actuarial_e_revaluedDeferred
import Definitions.hex_06.hex_43.Def_actuarial_e_deferredBundle

open ActuarialDeathE

theorem actuarial_e_deferred_refund_enabled (atExit : ℝ) (growth capitalFactor refund : ℕ → ℝ) (t : ℕ) : deferredBundle atExit growth capitalFactor refund true t = revaluedDeferred atExit growth t * capitalFactor t + refund t := by sorry
