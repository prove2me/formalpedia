-- Prove2me | Theorems.hex_3a.hex_4c.Thm_UpperTheory_Reformulated_B_CoefficientRingContainingIntegers_rc_coef
-- name    : UpperTheory.Reformulated.B.CoefficientRingContainingIntegers.rc_coef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:12.778323+00:00
-- url     : https://prove2.me/theorems/3a4c969c-5454-5b48-98f4-785dfe422c21
-- title:
--   Coefficient Ring Containing Integers: rc coef
-- statement:
--   The Coefficient Ring Containing Integers construction uses the rc coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ReducedCoefficients.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ReducedCoefficients.lean#L8-L19

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_22.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLeOne
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DvrOfNormIntegral
import Definitions.hex_73.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ReducedCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.CoefficientRingContainingIntegers

theorem UpperTheory.Reformulated.B.CoefficientRingContainingIntegers.rc_coef {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] :
    ∃ c : UpperTheory.V.HV.Coef l, ∀ x ∈ K, ‖x‖ ≤ 1 → x ∈ c.O := by sorry
