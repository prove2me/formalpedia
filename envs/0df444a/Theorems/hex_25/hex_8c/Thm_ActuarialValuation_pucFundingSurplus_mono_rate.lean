-- Prove2me | Theorems.hex_25.hex_8c.Thm_ActuarialValuation_pucFundingSurplus_mono_rate
-- name    : ActuarialValuation.pucFundingSurplus_mono_rate
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T06:15:02.58299+00:00
-- url     : https://prove2.me/theorems/258c40c7-fbcb-4bb1-810c-44d3df37eb68
-- title:
--   Funding shortfall and contribution amortisation: pucFundingSurplus_mono_rate
-- statement:
--   Increased contributions cannot reduce actuarial funding surplus when contribution payroll PV is nonnegative. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   c_1\le c_2\Rightarrow S(c_1)\le S(c_2)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. American Academy of Actuaries, Fundamentals of Pension Accounting and Funding (2004), https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf; IFoA GN26 Pension Fund Terminology (2006), https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-1.pdf; IMF, Conducting Stress Tests of Defined Benefit Pension Plans (2014), https://www.elibrary.imf.org/display/book/9781484368589/ch012.xml. Parent topic: Projected unit credit pension funding, service attribution, normal cost, actuarial liability and amortisation of unfunded pension liabilities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_1f.hex_d9.Def_actuarial_pucFundingSurplus

namespace ActuarialValuation

theorem pucFundingSurplus_mono_rate (a al base c1 c2 : ℝ) (hb : 0 ≤ base) (h : c1 ≤ c2) : pucFundingSurplus a c1 base al ≤ pucFundingSurplus a c2 base al := by sorry

end ActuarialValuation
