-- Prove2me | Theorems.hex_11.hex_04.Thm_GlobalTheory_T_exists_splitPureTypePeriod_of_signatureSplit
-- name    : GlobalTheory.T.exists_splitPureTypePeriod_of_signatureSplit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:41:24.176618+00:00
-- url     : https://prove2.me/theorems/1104c575-e32a-5424-aa7a-799da18fc607
-- title:
--   T: exists split Pure Type Period of signature Split
-- statement:
--   The T construction uses the exists split Pure Type Period of signature Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsSplitPureTypePeriodOfSignatureSplitStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsSplitPureTypePeriodOfSignatureSplitStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPureTypePeriodOfSignatureSplit
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_d7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPureTypePeriodOfSignatureSplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_splitPureTypePeriod_of_signatureSplit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)), IsTypeFn H D.p D.q ty → SplitLat D → ∃ (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P), IsSplit hP := by sorry
