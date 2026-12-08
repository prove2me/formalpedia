-- Prove2me | Theorems.hex_38.hex_db.Thm_P2M_GlobalTheory_HeisTarget_symplOH_skew__9b36a140474b
-- name    : P2M_GlobalTheory_HeisTarget_symplOH_skew__9b36a140474b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:42:18.348711+00:00
-- url     : https://prove2.me/theorems/38db981a-0021-5f27-93be-5ff1d2475df5
-- title:
--   P2 M Global Theory Heis Target sympl OH skew  9b36a140474b: P2 M Global Theory Heis Target sympl OH skew  9b36a140474b
-- statement:
--   The P2 M Global Theory Heis Target sympl OH skew  9b36a140474b construction uses the P2 M Global Theory Heis Target sympl OH skew  9b36a140474b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergThetaMixedModelTargetOfMixedModel.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergThetaMixedModelTargetOfMixedModel.lean#L21-L22

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittMixedCoordsConjHermitianAdjointStatement
import Definitions.hex_da.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenbergStatement
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeisTarget
variable {D : D7}

theorem P2M_GlobalTheory_HeisTarget_symplOH_skew__9b36a140474b (S T : HSp D) (x y : WO S T) : symplOH S T y x = -symplOH S T x y := by sorry

alias «GlobalTheory».«HeisTarget».«symplOH_skew'» := P2M_GlobalTheory_HeisTarget_symplOH_skew__9b36a140474b
