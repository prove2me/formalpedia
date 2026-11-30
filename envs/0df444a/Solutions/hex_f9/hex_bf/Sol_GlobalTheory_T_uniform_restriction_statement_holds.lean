-- Prove2me | solution 1 for GlobalTheory.T.uniform_restriction_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:58:24.224742+00:00
-- url     : https://prove2.me/submissions/c6d785d4-9871-4a4f-85d5-56fb5f45f12a

import Mathlib
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Theorems.hex_96.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Giv_unifRestrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnifRestrictStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.unifRestrict | exact GlobalTheory.CompanionTheory.Ar.Giv.unifRestrict | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.unifRestrict <;> assumption)
end _root_.GlobalTheory.T
