-- Prove2me | Theorems.hex_16.hex_9d.Thm_P2M_GlobalTheory_StdUnn_CartanMove_mt_mul__ac775aa994ea
-- name    : P2M_GlobalTheory_StdUnn_CartanMove_mt_mul__ac775aa994ea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:45:58.075707+00:00
-- url     : https://prove2.me/theorems/169d37e2-bc78-54cc-806f-bf73461b4898
-- title:
--   P2 M Global Theory Std Unn Cartan Move mt mul  ac775aa994ea: P2 M Global Theory Std Unn Cartan Move mt mul  ac775aa994ea
-- statement:
--   The P2 M Global Theory Std Unn Cartan Move mt mul  ac775aa994ea construction uses the P2 M Global Theory Std Unn Cartan Move mt mul  ac775aa994ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompactCommutingCartanInvolutionMovedStandard.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompactCommutingCartanInvolutionMovedStandard.lean#L25-L27

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_d1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaximalCompactUnnComponentStandardCartanInStatement
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCartanInvStandardInvolutionDoubledGramStatement
import Definitions.hex_55.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanInvolutionEqOfCommuteStatement
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariant
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_64.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactCommutingCartanInvolutionMovedStandard
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.CartanMove
variable {D : D7}

theorem P2M_GlobalTheory_StdUnn_CartanMove_mt_mul__ac775aa994ea (V : HSp D) (g h : GA D V) :
    Formalism.L2.Theta.mt V (g * h) = Formalism.L2.Theta.mt V g * Formalism.L2.Theta.mt V h := by sorry

alias «GlobalTheory».«StdUnn».«CartanMove».«mt_mul'» := P2M_GlobalTheory_StdUnn_CartanMove_mt_mul__ac775aa994ea
