-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.log_norm_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:22.103399+00:00
-- url     : https://prove2.me/submissions/881bdec0-b55f-4f22-9b88-2e1e78f01388

import Definitions.hex_66.hex_7b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenOfPoincareLelongHyperplane
import Definitions.hex_b1.hex_c4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogInt
import Definitions.hex_ac.hex_84.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenCoord
import Definitions.hex_31.hex_2a.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HasCompactSupportCompHypInclAt
import Definitions.hex_30.hex_78.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ProjectiveLineZeroFormHolds
import Theorems.hex_6c.hex_5b.Thm_ReciprocityTheory_AnForm_A_hypInclAt_zero
import Theorems.hex_50.hex_de.Thm_ReciprocityTheory_AnForm_A_log_norm_integral_at_coordinate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Filter Topology
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution : PoincareLelongHyperplane := by
  intro n U v φ hp
  have hf : (hypInclAt (n := n) 0) = hypIncl := funext hypInclAt_zero
  have h := log_norm_integral_at_coordinate n 0 U v φ hp
  unfold densHypAt at h
  rw [hf] at h
  exact h
end ReciprocityTheory.AnForm.A
