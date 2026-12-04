-- Prove2me | Theorems.hex_36.hex_0d.Thm_GlobalTheory_FrobStick_AtData_atData
-- name    : GlobalTheory.FrobStick.AtData.atData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:55:17.511166+00:00
-- url     : https://prove2.me/theorems/360dca15-a9c9-5cde-ad47-ea5518769589
-- title:
--   At Data: at Data
-- statement:
--   The At Data construction uses the at Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GenusOneDatumModelLatticeAlgebraicData.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GenusOneDatumModelLatticeAlgebraicData.lean#L43-L57

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColA
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusOneDatumModelLatticeAlgebraicData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open PowerSeries
open GlobalTheory GlobalTheory.FrobStick GlobalTheory.FrobStick.AtData

theorem GlobalTheory.FrobStick.AtData.atData : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → IsWq g.W g.wq ∧ IsLat g.abelian₂ ∧ g2 g.abelian₂ ∈ Qbar ∧ g3 g.abelian₂ ∈ Qbar ∧ AlgEnt (sgStar g.abelian₂) ∧ ∃ v : ℂ, v ∉ g.abelian₂ ∧ wpF g.abelian₂ v ∈ Qbar := by sorry
