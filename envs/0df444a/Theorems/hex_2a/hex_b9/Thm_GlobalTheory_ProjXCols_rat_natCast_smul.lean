-- Prove2me | Theorems.hex_2a.hex_b9.Thm_GlobalTheory_ProjXCols_rat_natCast_smul
-- name    : GlobalTheory.ProjXCols.rat_natCast_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:41:18.785489+00:00
-- url     : https://prove2.me/theorems/2ab9807f-6ade-5538-b637-44c1c8e08e0e
-- title:
--   Proj XCols: rat nat Cast smul
-- statement:
--   The Proj XCols construction uses the rat nat Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NsmulProjectionXColumnsMemSelfDualLattice.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NsmulProjectionXColumnsMemSelfDualLattice.lean#L62-L65

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_e3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridCoreIffFirstRowExtByZero
import Definitions.hex_bf.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLatDlOfIsOrthCo
import Definitions.hex_8c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NsmulProjectionXColumnsMemSelfDualLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat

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
open GlobalTheory GlobalTheory.ProjXCols
variable {D : D7}

theorem GlobalTheory.ProjXCols.rat_natCast_smul {m n : ℕ} (N : ℕ) (X : Matrix (Fin m) (Fin n) D.host.E) :
    (rat ((N : D.host.E) • X) : Mx D m n) = N • (rat X : Mx D m n) := by sorry
