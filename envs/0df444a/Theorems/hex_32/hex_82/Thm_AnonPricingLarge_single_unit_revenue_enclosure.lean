-- Prove2me | Theorems.hex_32.hex_82.Thm_AnonPricingLarge_single_unit_revenue_enclosure
-- name    : AnonPricingLarge.single_unit_revenue_enclosure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:26:32.971773+00:00
-- url     : https://prove2.me/theorems/3282c1e5-dfff-5fda-876f-a01bef572a7b
-- title:
--   Numerical enclosure for the single-unit revenue integral
-- statement:
--   Let $V_1=2+\int_1^\infty(1-e^{-Q_1^*(x)})\,dx$ be the single-unit revenue integral. Its value lies in the interval
--   $$2.47615\le V_1<2.47625.$$
--
--   This enclosure specifies the precision of the numerical value used in the single-unit comparison.
-- source:
--   Y. Jin and Y. Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 3.4, case k=1, p. 17, numerical evaluation following equation (14), with the rounding interval of the mission.

import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
open AnonPricingLarge
open scoped ENNReal

theorem AnonPricingLarge.single_unit_revenue_enclosure : 2.47615 ≤ V1 ∧ V1 < 2.47625 := by sorry
