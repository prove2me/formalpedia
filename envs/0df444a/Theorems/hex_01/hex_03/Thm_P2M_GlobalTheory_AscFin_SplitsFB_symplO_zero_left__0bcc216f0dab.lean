-- Prove2me | Theorems.hex_01.hex_03.Thm_P2M_GlobalTheory_AscFin_SplitsFB_symplO_zero_left__0bcc216f0dab
-- name    : P2M_GlobalTheory_AscFin_SplitsFB_symplO_zero_left__0bcc216f0dab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:08.197756+00:00
-- url     : https://prove2.me/theorems/0103e0d8-018c-5d59-a9b7-9edd3416109e
-- title:
--   P2 M Global Theory Asc Fin Splits FB sympl O zero left  0bcc216f0dab: P2 M Global Theory Asc Fin Splits FB sympl O zero left  0bcc216f0dab
-- statement:
--   The P2 M Global Theory Asc Fin Splits FB sympl O zero left  0bcc216f0dab construction uses the P2 M Global Theory Asc Fin Splits FB sympl O zero left  0bcc216f0dab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiToBesselLatticeSplits.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiToBesselLatticeSplits.lean#L37-L39

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_bb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlacesStatement
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMapsStatement
import Definitions.hex_a6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittProjectionsStatement
import Definitions.hex_7c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjectionsStatement
import Definitions.hex_b1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowLeSelfDualHomLatticeShiftStatement
import Definitions.hex_6a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBasePointCharacterTrivialDepthLattiStatement
import Definitions.hex_f3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselLatticeSplits
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_00.hex_1e.Thm_P2M_GlobalTheory_MixUnip_symplO_zero_left__20346d69d616

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.SplitsFB

theorem P2M_GlobalTheory_AscFin_SplitsFB_symplO_zero_left__0bcc216f0dab {D : D7} (S T : HSp D) (y : WO S T) : symplO S T 0 y = 0 := by sorry

alias «GlobalTheory».«AscFin».«SplitsFB».«symplO_zero_left'» := P2M_GlobalTheory_AscFin_SplitsFB_symplO_zero_left__0bcc216f0dab
