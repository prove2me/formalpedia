-- Prove2me | solution 1 for GlobalTheory.T.valuation_eq_exp_neg_of_pow_eq_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:48:16.280694+00:00
-- url     : https://prove2.me/submissions/3725f0cc-22aa-41db-a1f9-5391d1053226

import Mathlib
import Definitions.hex_4e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPow
import Mathlib
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPowStatement
import Theorems.hex_cd.hex_37.Thm_GlobalTheory_valuation_of_generator_of_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (n : ℕ) (π : 𝓞 K), 𝔭.asIdeal ^ n = Ideal.span {π} → 𝔭.valuation K (π : K) = WithZero.exp (-(n : ℤ)) := by
  first | exact @GlobalTheory.valuation_of_generator_of_pow | exact GlobalTheory.valuation_of_generator_of_pow | (intros; apply GlobalTheory.valuation_of_generator_of_pow <;> assumption)
end _root_.GlobalTheory.T
