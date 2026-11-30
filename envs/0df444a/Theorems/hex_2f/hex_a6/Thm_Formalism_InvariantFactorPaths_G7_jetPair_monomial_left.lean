-- Prove2me | Theorems.hex_2f.hex_a6.Thm_Formalism_InvariantFactorPaths_G7_jetPair_monomial_left
-- name    : Formalism.InvariantFactorPaths.G7.jetPair_monomial_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:33:36.277515+00:00
-- url     : https://prove2.me/theorems/2fa6966e-cd9e-4367-aed5-96b3fbd9bedf
-- title:
--   G7: jet Pair monomial left
-- statement:
--   The G7 construction uses the jet Pair monomial left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean#L128-L133

import Mathlib
import Definitions.hex_e8.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementAB
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_7a.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BiHomSum
import Definitions.hex_a3.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegLESum
import Definitions.hex_a9.hex_33.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_FinsuppStepInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (jetPair)
variable {K ι : Type} [Field K]

theorem Formalism.InvariantFactorPaths.G7.jetPair_monomial_left (κ : ι →₀ ℕ) (a : K) (F : MvPowerSeries ι K) :
    jetPair (MvPolynomial.monomial κ a) F =
      a * ((Formalism.DworkPowerSeriesWeights.mfact κ : ℕ) : K) * MvPowerSeries.coeff κ F := by sorry
