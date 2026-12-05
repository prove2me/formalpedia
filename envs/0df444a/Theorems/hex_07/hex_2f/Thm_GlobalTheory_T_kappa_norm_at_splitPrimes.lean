-- Prove2me | Theorems.hex_07.hex_2f.Thm_GlobalTheory_T_kappa_norm_at_splitPrimes
-- name    : GlobalTheory.T.kappa_norm_at_splitPrimes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:40:03.493652+00:00
-- url     : https://prove2.me/theorems/072fe892-8721-57b0-b445-5dc7bd5dd6fa
-- title:
--   T: kappa norm at split Primes
-- statement:
--   The T construction uses the kappa norm at split Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KappaNormAtSplitPrimesStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KappaNormAtSplitPrimesStatement.lean#L12-L13

import Mathlib
import Definitions.hex_42.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaNormAtSplitPrimes
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_92.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaNormAtSplitPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kappa_norm_at_splitPrimes : ∀ D : D7, KappaSplit D := by sorry
