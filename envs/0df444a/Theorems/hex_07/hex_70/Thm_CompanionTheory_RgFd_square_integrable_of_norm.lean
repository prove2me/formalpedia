-- Prove2me | Theorems.hex_07.hex_70.Thm_CompanionTheory_RgFd_square_integrable_of_norm
-- name    : CompanionTheory.RgFd.square_integrable_of_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:58.407158+00:00
-- url     : https://prove2.me/theorems/0770646c-c887-5e32-b74e-d984f94a737a
-- title:
--   Rg Fd: square integrable of norm
-- statement:
--   The Rg Fd construction uses the square integrable of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/SignDefiniteness/ExplicitFunctionSquareIntegrable.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/SignDefiniteness/ExplicitFunctionSquareIntegrable.lean#L33-L57

import Definitions.hex_50.hex_86.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_HlamStable
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_f8.hex_22.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_SignDefiniteness_ExplicitFunctionSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem CompanionTheory.RgFd.square_integrable_of_norm : PsiNorm → CompanionTheory.RgDs.ExplicitFunctionSquareIntegrable := by sorry
