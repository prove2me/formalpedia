-- Prove2me | Theorems.hex_37.hex_a5.Thm_P2M_GlobalTheory_Core_Rk_Level_mt_mul__a61f96d6dc74
-- name    : P2M_GlobalTheory_Core_Rk_Level_mt_mul__a61f96d6dc74
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:28:59.964497+00:00
-- url     : https://prove2.me/theorems/37a54871-1456-56c4-8ad3-f2ff04eabd22
-- title:
--   P2 M Global Theory Core Rk Level mt mul  a61f96d6dc74: P2 M Global Theory Core Rk Level mt mul  a61f96d6dc74
-- statement:
--   The P2 M Global Theory Core Rk Level mt mul  a61f96d6dc74 construction uses the P2 M Global Theory Core Rk Level mt mul  a61f96d6dc74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCommonLevelCompactTranslatesThetaFunction.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCommonLevelCompactTranslatesThetaFunction.lean#L14-L16

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_cf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelCompactTranslatesThetaFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Level

theorem P2M_GlobalTheory_Core_Rk_Level_mt_mul__a61f96d6dc74 {D : D7} (V : HSp D) (g h : GA D V) :
    Formalism.L2.Theta.mt V (g * h) = Formalism.L2.Theta.mt V g * Formalism.L2.Theta.mt V h := by sorry

alias «GlobalTheory».«Core».«Rk».«Level».«mt_mul'» := P2M_GlobalTheory_Core_Rk_Level_mt_mul__a61f96d6dc74
