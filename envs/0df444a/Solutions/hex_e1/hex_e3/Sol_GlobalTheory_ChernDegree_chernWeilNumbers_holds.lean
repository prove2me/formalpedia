-- Prove2me | solution 1 for GlobalTheory.ChernDegree.chernWeilNumbers_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:16:09.286317+00:00
-- url     : https://prove2.me/submissions/5a3e15c8-3811-45b3-962b-e990f8c7cf01

import Mathlib
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_10.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernWeilNumbersOfDegreeEqChernIntegralStatement
import Definitions.hex_cb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeEqIntegralTopChernFormComplexStatement
import Definitions.hex_f0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernNumbersEqIntegralChernFormsSmoothMetric
import Theorems.hex_58.hex_14.Thm_GlobalTheory_T_chernWeilNumbers_of_degree_eq_chernIntegral
import Theorems.hex_9c.hex_66.Thm_GlobalTheory_T_degree_eq_integral_topChernForm_complex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChernDegree
namespace GlobalTheory.ChernDegree
theorem _root_.solution : GlobalTheory.Published.ChernWeilNumbers :=
  GlobalTheory.T.chernWeilNumbers_of_degree_eq_chernIntegral GlobalTheory.T.degree_eq_integral_topChernForm_complex
end GlobalTheory.ChernDegree
