-- Prove2me | Theorems.hex_26.hex_72.Thm_BaseChangeColon_intNumL_of_zero_mem
-- name    : BaseChangeColon.intNumL_of_zero_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:52.580218+00:00
-- url     : https://prove2.me/theorems/26729298-a176-5c2d-97b6-25ba7d55a33a
-- title:
--   Base Change Colon: int Num L of zero mem
-- statement:
--   The Base Change Colon construction uses the int Num L of zero mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlagFrameOfPointIdeal.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlagFrameOfPointIdeal.lean#L23-L31

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProjIdealIndependentOfBasis
import Definitions.hex_f2.hex_08.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlagFrameOfPointIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open BaseChangeColon

theorem BaseChangeColon.intNumL_of_zero_mem {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type}
    (V : Ideal (MRing ι F)) (l : List (K → ℤ)) (hl : (0 : K → ℤ) ∈ l) : intNumL F V l = 0 := by sorry
