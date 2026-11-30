-- Prove2me | solution 1 for GlobalTheory.T.exists_span_prime_eq_pow_mul_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:44.521792+00:00
-- url     : https://prove2.me/submissions/76150013-9244-4fab-8520-b782c09ad5be

import Mathlib
import Definitions.hex_36.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxIdealExactPowDvdSpanPrime
import Mathlib
import Definitions.hex_2c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxIdealExactPowDvdSpanPrimeStatement
import Theorems.hex_78.hex_1f.Thm_GlobalTheory_maxIdeal_exact_pow_dvd_span_prime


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
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (l e : ℕ), l.Prime → ∀ (la : Ideal (𝓞 L)) [la.IsMaximal], ((l : ℕ) : 𝓞 L) ∈ la → ((l : ℕ) : 𝓞 L) ∉ la ^ (e + 1) → ∃ (e' : ℕ) (J : Ideal (𝓞 L)), 0 < e' ∧ e' ≤ e ∧ la ⊔ J = ⊤ ∧ Ideal.span {((l : ℕ) : 𝓞 L)} = la ^ e' * J := by
  first | exact @GlobalTheory.maxIdeal_exact_pow_dvd_span_prime | exact GlobalTheory.maxIdeal_exact_pow_dvd_span_prime | (intros; apply GlobalTheory.maxIdeal_exact_pow_dvd_span_prime <;> assumption)
end _root_.GlobalTheory.T
