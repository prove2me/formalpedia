-- Prove2me | Theorems.hex_1a.hex_ae.Thm_GlobalTheory_SigmaConj_ode_reduce
-- name    : GlobalTheory.SigmaConj.ode_reduce
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:38.424624+00:00
-- url     : https://prove2.me/theorems/1aae282e-0b14-55c6-8988-488a4471d98f
-- title:
--   Sigma Conj: ode reduce
-- statement:
--   The Sigma Conj construction uses the ode reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L109-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L109-L122

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
open PowerSeries
variable {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.SigmaConj.ode_reduce {s a b : ℂ} {U V : ℂ⟦X⟧} (hUV : U * V = 1) (h : OdeSer s a b (X * U)) :
    (X * d⁄dX ℂ (wSer s (X * U) * V ^ 2) - 2 * (wSer s (X * U) * V ^ 2)) ^ 2 =
      4 * (wSer s (X * U) * V ^ 2) ^ 3 - C a * X ^ 4 * (wSer s (X * U) * V ^ 2) - C b * X ^ 6 := by sorry
