-- Prove2me | Theorems.hex_21.hex_02.Thm_actuarial_e_qualified_contract_overlap
-- name    : actuarial_e_qualified_contract_overlap
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T20:03:24.056017+00:00
-- url     : https://prove2.me/theorems/210251d7-ccf7-4fdb-a78f-61c1344116ff
-- title:
--   Entire insured pension benefit corrected for survivor-guarantee overlap
-- statement:
--   Entire insured pension benefit corrected for survivor-guarantee overlap. Death and member benefits stay fixed while a qualifying spouse's overlapping guaranteed-term instalments are suppressed. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   V_{\text{event}}(q,0)=V_{\text{event}}(q,1)+V_O(q)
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
import Definitions.hex_ee.hex_01.Def_actuarial_e_qualifiedOverlapEPV
import Definitions.hex_d7.hex_35.Def_actuarial_e_qualifiedContractEPV

open ActuarialDeathE

theorem actuarial_e_qualified_contract_overlap (h n e r g : ℕ) (p : ℕ → ℕ → ℝ) (q disc service defer retire base a b c increase : ℕ → ℝ) : qualifiedContractEPV h n e r g p q disc service defer retire base a b c increase false = qualifiedContractEPV h n e r g p q disc service defer retire base a b c increase true + qualifiedOverlapEPV h n r g p q disc c increase := by sorry
