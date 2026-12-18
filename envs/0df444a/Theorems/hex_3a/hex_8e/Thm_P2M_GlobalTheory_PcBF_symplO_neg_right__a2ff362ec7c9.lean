-- Prove2me | Theorems.hex_3a.hex_8e.Thm_P2M_GlobalTheory_PcBF_symplO_neg_right__a2ff362ec7c9
-- name    : P2M_GlobalTheory_PcBF_symplO_neg_right__a2ff362ec7c9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:59:39.507946+00:00
-- url     : https://prove2.me/theorems/3a8ef627-f9e7-595b-826c-9cf6d54dcf2f
-- title:
--   P2 M Global Theory Pc BF sympl O neg right  a2ff362ec7c9: P2 M Global Theory Pc BF sympl O neg right  a2ff362ec7c9
-- statement:
--   The P2 M Global Theory Pc BF sympl O neg right  a2ff362ec7c9 construction uses the P2 M Global Theory Pc BF sympl O neg right  a2ff362ec7c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiMixedPiecesAdmissible.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiMixedPiecesAdmissible.lean#L30-L33

import Mathlib
import Definitions.hex_67.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLatticeStandardParabolicStatement
import Definitions.hex_47.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiAnnihilatorPieceCompactOpenStatement
import Definitions.hex_e6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBFiniteAdelicLatticesStatement
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BidualityDepthLatticePieceBesselStepStatement
import Definitions.hex_2e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBMutualAnnihilatorsStatement
import Definitions.hex_d4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialBesselStepUnitriangularStatement
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCorePieceFiniteNonzeroVacuumStatement
import Definitions.hex_28.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiDepthLatticeSplitsStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ec.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiMixedPiecesAdmissible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt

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
open GlobalTheory GlobalTheory.PcBF
variable {D : D7}

theorem P2M_GlobalTheory_PcBF_symplO_neg_right__a2ff362ec7c9 (S T : HSp D) (x y : WO S T) : symplO S T x (-y) = - symplO S T x y := by sorry

alias «GlobalTheory».«PcBF».«symplO_neg_right'» := P2M_GlobalTheory_PcBF_symplO_neg_right__a2ff362ec7c9
