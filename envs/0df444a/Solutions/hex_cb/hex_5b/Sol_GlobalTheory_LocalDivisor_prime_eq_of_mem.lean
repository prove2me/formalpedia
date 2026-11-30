-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.prime_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:20:21.175359+00:00
-- url     : https://prove2.me/submissions/684722c4-3cc5-4582-95b4-e68138bb4f51

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_7b.hex_f5.Thm_GlobalTheory_LocalDivisor_natCast_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {ℓ ℓ' : ℕ} (h : ℓ.Prime) (h' : ℓ'.Prime)
    (hm : (ℓ : 𝓞 E) ∈ P.asIdeal) (hm' : (ℓ' : 𝓞 E) ∈ P.asIdeal) : ℓ = ℓ' := by
  by_contra hne
  exact natCast_not_mem P h hm (by rwa [Nat.prime_dvd_prime_iff_eq h h']) hm'
end GlobalTheory.LocalDivisor
