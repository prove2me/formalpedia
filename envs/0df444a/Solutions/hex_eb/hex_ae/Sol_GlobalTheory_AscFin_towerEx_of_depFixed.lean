-- Prove2me | solution 1 for GlobalTheory.AscFin.towerEx_of_depFixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:07:56.893262+00:00
-- url     : https://prove2.me/submissions/c5fe3172-dbf4-4fe2-8ee7-2bf642a37c58

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_27.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStandardAuxiliaryFramesAllRowGridsStatement
import Definitions.hex_3f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEndsStatement
import Definitions.hex_8d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesGoodRowGridsStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGoodGridFramesOfDepthFixed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e8.hex_21.Thm_GlobalTheory_T_exists_standardAuxiliaryFrames_allRowGrids
import Theorems.hex_b8.hex_25.Thm_GlobalTheory_T_standardAuxiliaryFrames_fit_grid_ends
import Theorems.hex_52.hex_07.Thm_GlobalTheory_T_standardAuxiliaryFrames_good_row_grids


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
open GlobalTheory GlobalTheory.AscFin
namespace GlobalTheory.AscFin
theorem _root_.solution : GlobalTheory.SepRows.DepFixed → GlobalTheory.Asc.TowerEx := by
  intro hd D hq T L μ0 hL sc G W M hM v
  obtain ⟨F, hF⟩ := GlobalTheory.T.exists_standardAuxiliaryFrames_allRowGrids D hq T L μ0 hL sc G W M hM
  exact ⟨F, GlobalTheory.T.standardAuxiliaryFrames_fit_grid_ends D hq T L μ0 hL sc G W M hM v F hF, lineLat F,
    GlobalTheory.T.standardAuxiliaryFrames_good_row_grids hd D hq T L μ0 hL sc G W M hM v F hF⟩
end GlobalTheory.AscFin
