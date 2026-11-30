-- Prove2me | Theorems.hex_12.hex_63.Thm_ActuarialValuation_pfSurplus_conservation
-- name    : ActuarialValuation.pfSurplus_conservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:08:03.446619+00:00
-- url     : https://prove2.me/theorems/12638a4d-f25d-4b47-a8b8-051aa30b8f5e
-- title:
--   Fund asset rollforward and exact surplus attribution: pfSurplus_conservation
-- statement:
--   The movement in assets less liabilities equals contribution and experience attribution. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   S_{t+1}-S_t=(A_{t+1}-A_t)-(L_{t+1}-L_t)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 7. Institute and Faculty of Actuaries, GN26 Pension Fund Terminology, §§4.5–4.9, https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-0.pdf; OECD Working Paper, Funding Rules and Actuarial Methods, §§74–76, https://www.oecd.org/content/dam/oecd/en/publications/reports/2006/10/funding-rules-and-actuarial-methods_g17a1941/274307371724.pdf; Actuarial Standards Board ASOP No.4, https://www.actuarialstandardsboard.org/asops/measuring-pension-obligations-determining-pension-plan-costs-contributions/. Parent topic: Entry age and attained age normal costs, aggregate and modified contributions, deficit amortisation and exact funding-surplus rollforward. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-0.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_9c.hex_af.Def_actuarial_pfAssetsNext
import Definitions.hex_67.hex_5d.Def_actuarial_pfLiabilitiesNext
import Definitions.hex_1f.hex_b6.Def_actuarial_pfSurplus
import Definitions.hex_72.hex_85.Def_actuarial_pfSurplusMovement

namespace ActuarialValuation

theorem pfSurplus_conservation (a l c i benefits expenses service interest lb assumptions : ℝ) : pfSurplus (pfAssetsNext a c i benefits expenses) (pfLiabilitiesNext l service interest lb assumptions)-pfSurplus a l=pfSurplusMovement c i benefits expenses service interest lb assumptions := by sorry

end ActuarialValuation
