-- Prove2me | Theorems.hex_07.hex_20.Thm_GlobalTheory_TwV_DelA_sgRev_ne_zero_of_sq
-- name    : GlobalTheory.TwV.DelA.sgRev_ne_zero_of_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:24.421772+00:00
-- url     : https://prove2.me/theorems/0720090d-b604-55f7-a6fc-bc5ddee55d28
-- title:
--   Del A: sg Rev ne zero of sq
-- statement:
--   The Del A construction uses the sg Rev ne zero of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FramePolynomialsWeightRealisedNextLevel.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FramePolynomialsWeightRealisedNextLevel.lean#L16-L16

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevelsStatement
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightPolynomialDivDetPowEqPolyOfBlockMatricesStatement
import Definitions.hex_c7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.sgRev_ne_zero_of_sq (n : ℕ) : sgRev n ≠ 0 := by sorry
