-- Prove2me | Theorems.hex_16.hex_4d.Thm_PositivityTheory_ThKR_polynomial_vanishing_of_compactness
-- name    : PositivityTheory.ThKR.polynomial_vanishing_of_compactness
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:20:48.334485+00:00
-- url     : https://prove2.me/theorems/164dbcbb-c6b3-5793-bbe2-b858e047ce0d
-- title:
--   Th KR: polynomial vanishing of compactness
-- statement:
--   The Th KR construction uses the polynomial vanishing of compactness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/TopPolarZero/PolZero.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/TopPolarZero/PolZero.lean#L35-L45

import Mathlib
import Definitions.hex_46.hex_0b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BotAsm
import Definitions.hex_11.hex_92.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NormZeta
import Definitions.hex_18.hex_a8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CoefLine
import Definitions.hex_7e.hex_cf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermCpt
import Definitions.hex_7b.hex_65.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerHalf
import Definitions.hex_f0.hex_07.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInert
import Definitions.hex_dc.hex_32.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplit
import Definitions.hex_58.hex_55.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FinLevel
import Definitions.hex_ce.hex_61.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CartanBound2
import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Definitions.hex_77.hex_44.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EisCont
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_70.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NearUnits
import Definitions.hex_7e.hex_35.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PresDOf
import Definitions.hex_98.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsFin
import Definitions.hex_77.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstFin
import Definitions.hex_17.hex_c2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDist
import Definitions.hex_00.hex_58.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OrthAn
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Definitions.hex_fa.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HeightGLLe
import Definitions.hex_b4.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SiegelWeilAnisoOf
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
import Definitions.hex_09.hex_80.Def_Development_WeilBound_ThetaLifts_Reductions_TopPolarZero_PolZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEst (GrpTop EpsOf SiegelAll FinVolU)
open PositivityTheory.ThKF (Unimod ArchOp ICont PureAct CartanConj CartanMove)

theorem PositivityTheory.ThKR.polynomial_vanishing_of_compactness (p0 : SiegelWeilStd) (p2 : EisBL) (p5 : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne)
    (hN : NonZeroAn) (hF : Factor) (hM : MatchEx) (hB : ThetaBasic) (hW : WeilConv) (hD : KDecay) (hI : ICont)
    (g1 : GrpTop) (g2 : EpsOf) (g3 : SiegelAll) (g4 : FinVolU) (g5 : Unimod) : PolZero := by sorry
