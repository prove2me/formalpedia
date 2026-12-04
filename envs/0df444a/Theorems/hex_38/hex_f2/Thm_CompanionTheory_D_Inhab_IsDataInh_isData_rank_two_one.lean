-- Prove2me | Theorems.hex_38.hex_f2.Thm_CompanionTheory_D_Inhab_IsDataInh_isData_rank_two_one
-- name    : CompanionTheory.D.Inhab.IsDataInh.isData_rank_two_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:26:52.547129+00:00
-- url     : https://prove2.me/theorems/38f270af-d073-5700-8d43-c05b6e5aee40
-- title:
--   Is Data Inh: is Data rank two one
-- statement:
--   The Is Data Inh construction uses the is Data rank two one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L130-L137

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.IsDataInh
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5

theorem CompanionTheory.D.Inhab.IsDataInh.isData_rank_two_one (l0 : ℕ) :
    ∃ (X : ActualOps placeRankTwoOne.k placeRankTwoOne.r (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1)) (μ : Measure (Mt 2 1))
      (L : R.LevelData (Pr (RadSp placeRankTwoOne.k placeRankTwoOne.r (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1))) placeRankTwoOne.r)
      (st : Fr.Start (Pr (RadSp placeRankTwoOne.k placeRankTwoOne.r (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1)))),
      IsData placeRankTwoOne (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1) X μ L st l0 := by sorry
