-- Prove2me | Theorems.hex_1f.hex_99.Thm_GlobalTheory_Models_ThroughLine_simple_chr
-- name    : GlobalTheory.Models.ThroughLine.simple_chr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:26.87281+00:00
-- url     : https://prove2.me/theorems/1f99ab98-250f-46a2-8a9b-682ef28527cf
-- title:
--   Through Line: simple chr
-- statement:
--   The Through Line construction uses the simple chr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsJordanHolderThroughLine.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsJordanHolderThroughLine.lean#L42-L49

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_b7.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSimplePiecesStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_64.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPushOfSurjective
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityAdditiveExactSequenceStatement
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHomStatement
import Definitions.hex_54.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJordanHolderThroughLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.ThroughLine
variable {k G : Type} [Field k] [Group G]

theorem GlobalTheory.Models.ThroughLine.simple_chr (χ : G →* kˣ) : IsSimpleModule (MonoidAlgebra k G) (chr χ).ρ.asModule := by sorry
