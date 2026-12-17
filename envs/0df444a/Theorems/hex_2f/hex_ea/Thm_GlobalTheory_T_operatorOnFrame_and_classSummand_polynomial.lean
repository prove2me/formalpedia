-- Prove2me | Theorems.hex_2f.hex_ea.Thm_GlobalTheory_T_operatorOnFrame_and_classSummand_polynomial
-- name    : GlobalTheory.T.operatorOnFrame_and_classSummand_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:06:56.437222+00:00
-- url     : https://prove2.me/theorems/2feab100-e0e3-5775-bd36-f01dee402da2
-- title:
--   T: operator On Frame and class Summand polynomial
-- statement:
--   The T construction uses the operator On Frame and class Summand polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorOnFrameAndClassSummandPolynomialStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorOnFrameAndClassSummandPolynomialStatement.lean#L7-L8

import Mathlib
import Definitions.hex_05.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorOnFrameAndClassSummandPolynomial
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_65.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorOnFrameAndClassSummandPolynomialStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.operatorOnFrame_and_classSummand_polynomial : Formalism.L2.KerInert.SecondKernelDifference.ApplyFrame ∧ Formalism.L2.KerInert.SecondKernelDifference.EntQFrame := by sorry
