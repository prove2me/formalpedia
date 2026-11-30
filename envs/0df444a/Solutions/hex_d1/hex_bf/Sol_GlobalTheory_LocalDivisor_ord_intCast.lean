-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:29.114054+00:00
-- url     : https://prove2.me/submissions/b7d8e2dd-ee1b-460b-acc5-5c3302a9699e

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_b8.hex_6a.Thm_GlobalTheory_LocalDivisor_ord_neg
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_LocalDivisor_ord_natCast
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) {z : ℤ} (hz : z ≠ 0) :
    ord P (z : E) = padicValInt ℓ z * ord P (ℓ : E) := by
  have h := ord_natCast P hℓ hP (Int.natAbs_ne_zero.2 hz)
  have hv : padicValInt ℓ z = padicValNat ℓ z.natAbs := rfl
  rw [hv, ← h]
  rcases Int.natAbs_eq z with e | e
  · conv_lhs => rw [e]
    simp
  · conv_lhs => rw [e]
    rw [Int.cast_neg, ord_neg]
    simp
end GlobalTheory.LocalDivisor
