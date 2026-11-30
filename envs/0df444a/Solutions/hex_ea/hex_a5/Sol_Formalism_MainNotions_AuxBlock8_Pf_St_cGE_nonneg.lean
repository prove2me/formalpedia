-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.cGE_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:24:26.942464+00:00
-- url     : https://prove2.me/submissions/dcf40b7e-a8a9-476a-bff0-21b9a4c6655e

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (eps : ℝ) (he : 0 < eps) : 0 ≤ cGE eps := by
  unfold cGE
  have h1 : 0 ≤ 2 + 8 * eps + 3 := by linarith
  have h2 : (0 : ℝ) ≤ 10 ^ (6 * rE eps + 1) := by positivity
  have h3 : (0 : ℝ) ≤ 6 * (rE eps : ℝ) + 1 := by positivity
  have h4 := mul_nonneg h1 h2
  exact mul_nonneg (mul_nonneg (by linarith) h3) (by norm_num)
end Formalism.MainNotions.AuxBlock8.Pf.St
