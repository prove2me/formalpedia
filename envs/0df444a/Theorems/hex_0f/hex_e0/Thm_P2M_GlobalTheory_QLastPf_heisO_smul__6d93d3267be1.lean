-- Prove2me | Theorems.hex_0f.hex_e0.Thm_P2M_GlobalTheory_QLastPf_heisO_smul__6d93d3267be1
-- name    : P2M_GlobalTheory_QLastPf_heisO_smul__6d93d3267be1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:39:52.878951+00:00
-- url     : https://prove2.me/theorems/0fe08fbd-e6eb-567d-a02b-066c49a59d0d
-- title:
--   P2 M Global Theory QLast Pf heis O smul  6d93d3267be1: P2 M Global Theory QLast Pf heis O smul  6d93d3267be1
-- statement:
--   The P2 M Global Theory QLast Pf heis O smul  6d93d3267be1 construction uses the P2 M Global Theory QLast Pf heis O smul  6d93d3267be1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegralLawLastStepsOfLocalFactori.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegralLawLastStepsOfLocalFactori.lean#L18-L22

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_60.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceLastTwoLevelIndicesNeZeroStatement
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceNormalisedCombinationsPreserveThetaFunStatement
import Definitions.hex_96.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDoubleThetaLiftIntegrableLinearStatement
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsAllTwistPlacesStatement
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawLastStepsOfLocalFactori
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b7.hex_4d.Thm_P2M_GlobalTheory_HeisTaylor_heisO_smul__40414c480039
import Theorems.hex_f1.hex_73.Thm_P2M_GlobalTheory_LocMod_LinSpace_heisO_smul__2a1fdac362ab
import Theorems.hex_48.hex_85.Thm_P2M_GlobalTheory_ThetaMove_heisO_smul__1d49d0ae0ff1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QLastPf

theorem P2M_GlobalTheory_QLastPf_heisO_smul__6d93d3267be1 {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (u : WO S T) (a : ℂ) (f : WO S T → ℂ) :
    heisO ψ S T u (a • f) = a • heisO ψ S T u f := by sorry

alias «GlobalTheory».«QLastPf».«heisO_smul'» := P2M_GlobalTheory_QLastPf_heisO_smul__6d93d3267be1
