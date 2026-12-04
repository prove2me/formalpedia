-- Prove2me | Theorems.hex_48.hex_4b.Thm_GlobalTheory_MulLawTest_summary
-- name    : GlobalTheory.MulLawTest.summary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:41.217958+00:00
-- url     : https://prove2.me/theorems/484bc5fa-2d75-5c70-8080-1b29821ffe11
-- title:
--   Mul Law Test: summary
-- statement:
--   The Mul Law Test construction uses the summary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsDimOne.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsDimOne.lean#L94-L98

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsOfH0EqOneClosedFields
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawTest

theorem GlobalTheory.MulLawTest.summary : KerPowSt ∧ MulPullSt ∧ MulNSt ∧
    (∃ (P : PolAV (Spec (CommRingCat.of ℂ))) (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ P.A),
      InK P 2 x ∧ ¬ InK P 1 x ∧ ¬ InK P 3 x) ∧
    ∃ P : PolAV (Spec (CommRingCat.of ℂ)), mulA P.A 2 ≠ 𝟙 P.A := by sorry
