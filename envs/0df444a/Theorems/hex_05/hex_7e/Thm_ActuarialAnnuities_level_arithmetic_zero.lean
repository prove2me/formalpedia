-- Prove2me | Theorems.hex_05.hex_7e.Thm_ActuarialAnnuities_level_arithmetic_zero
-- name    : ActuarialAnnuities.level_arithmetic_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-12T20:02:41.715154+00:00
-- url     : https://prove2.me/theorems/057ee70d-b3f0-4709-8f93-625461295028
-- title:
--   Level Arithmetic Zero
-- statement:
--   A zero arithmetic progression is the level schedule.
--
--   Mathematical relation:
--
--   $$
--   s=0\Longrightarrow b_j=c
--   $$
--
--   Timing and admissibility conditions are the exact conditions of the declaration. Cash amounts are per instalment and present values are at valuation time zero.
-- source:
--   Original derived finite-cashflow result, contextual source page 161, Increasing annuities (Chapter 5, section 5.10). D. C. M. Dickson, M. R. Hardy and H. R. Waters (2020), Actuarial Mathematics for Life Contingent Risks, third edition, Cambridge University Press. https://www.cambridge.org/highereducation/books/actuarial-mathematics-for-life-contingent-risks/281DA4E8D523A6B23280ADC3D165AFDA/contents/4EB4E907782E2CD9CF0447D8F5DF1F6E. The cited page identifies the surrounding topic, not a numbered theorem with this exact Lean signature.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_7d.hex_db.Def_actuarial_bLevel
import Definitions.hex_df.hex_74.Def_actuarial_bArithmetic

namespace ActuarialAnnuities

theorem level_arithmetic_zero (a j : ℕ) (c : ℝ) : bArithmetic a c 0 j = bLevel c j := by sorry

end ActuarialAnnuities
