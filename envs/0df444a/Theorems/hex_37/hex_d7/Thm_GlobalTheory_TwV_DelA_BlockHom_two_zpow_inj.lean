-- Prove2me | Theorems.hex_37.hex_d7.Thm_GlobalTheory_TwV_DelA_BlockHom_two_zpow_inj
-- name    : GlobalTheory.TwV.DelA.BlockHom.two_zpow_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:19:07.92162+00:00
-- url     : https://prove2.me/theorems/37d77cc3-e6f8-5acb-b81f-448ec0917629
-- title:
--   Block Hom: two zpow inj
-- statement:
--   The Block Hom construction uses the two zpow inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealisingPolynomialBlockwiseHomogeneous.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealisingPolynomialBlockwiseHomogeneous.lean#L15-L18

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_6c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValueStatement
import Definitions.hex_f1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalModelPolynomialOnStdFramesInjectiveStatement
import Definitions.hex_f8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA GlobalTheory.TwV.DelA.BlockHom
open MvPolynomial

theorem GlobalTheory.TwV.DelA.BlockHom.two_zpow_inj {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by sorry
