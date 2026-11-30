-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.subst_altR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T09:52:49.360154+00:00
-- url     : https://prove2.me/submissions/45654524-6037-4a08-8e53-6b2de3f80b47

import Mathlib
import Definitions.hex_28.hex_74.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_CyclicPowerClassOfExpEquiv
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Definitions.hex_20.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BallRing
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Theorems.hex_0d.hex_0d.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_constantCoeff_altR
import Theorems.hex_ca.hex_28.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_altR_add_expand
import Theorems.hex_77.hex_cd.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_altR_pow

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
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7.LogarithmEquivalence
namespace Formalism.InvariantFactorPaths.G7.LogarithmEquivalence
theorem _root_.solution (R : Type) [CommRing R] {p : ℕ} (hp : p.Prime) [CharP R p] :
    (PowerSeries.subst (altR R p) (PowerSeries.X + PowerSeries.X ^ (p ^ 2) : PowerSeries R) :
      PowerSeries R) = PowerSeries.X := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_altR R hp.two_le)
  have hq : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  rw [PowerSeries.subst_add hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs, altR_pow R hp hq,
    altR_add_expand R hp.two_le hq]
end Formalism.InvariantFactorPaths.G7.LogarithmEquivalence
