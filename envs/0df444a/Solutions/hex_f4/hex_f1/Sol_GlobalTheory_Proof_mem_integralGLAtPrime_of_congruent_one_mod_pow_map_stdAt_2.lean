-- Prove2me | solution 2 for GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.map_stdAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:34.964545+00:00
-- url     : https://prove2.me/submissions/02e3c603-87c5-4219-95a9-065c5d08059a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLAtPrimeOfCongruentOneModPow
import Theorems.hex_1b.hex_fb.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_mem_stdAt
import Theorems.hex_f5.hex_ac.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_intAt_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (f : Sp E n →ₗ[E] Sp E n)
    (hf : ∀ a b, IntAt P (LinearMap.toMatrix' f a b)) {x : Sp E n} (hx : x ∈ stdAt E n P) :
    f x ∈ stdAt E n P := by
  rw [mem_stdAt] at hx ⊢
  intro i
  rw [← LinearMap.toMatrix'_mulVec]
  exact intAt_mulVec P _ hf x hx i
end GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
