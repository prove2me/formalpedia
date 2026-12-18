-- Prove2me | Theorems.hex_12.hex_5b.Thm_AnonPricingLarge_single_unit_upper
-- name    : AnonPricingLarge.single_unit_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:47:49.635621+00:00
-- url     : https://prove2.me/theorems/125b510b-673b-5099-b178-e87c18bd70ec
-- title:
--   Single-unit upper bound by the extremal Poisson revenue
-- statement:
--   Single-unit quasi-regular markets in the large-market limit have limiting revenue ratio at most the benchmark, where the benchmark is
--   $$V_1=2+\int_1^\infty (1-e^{-Q^*_1(x)})\,dx.$$
--   This is the upper-bound direction of the limiting revenue characterization.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Sections 3.2–3.4, Lemma 5 and the single-unit case of equation (14), p. 17.

import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
open AnonPricingLarge

theorem AnonPricingLarge.single_unit_upper : rho 1 ≤ ENNReal.ofReal V1 := by sorry
