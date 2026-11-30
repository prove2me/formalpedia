-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_natCast_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:49:49.978829+00:00
-- url     : https://prove2.me/submissions/4bd22c32-80b2-4a50-81b1-e0647ebc25ab

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_94.hex_8b.Thm_GlobalTheory_LocalDivisor_ord_algebraMap_eq_zero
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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) {d : ℕ} (hd : ¬ ℓ ∣ d) : ord P (d : E) = 0 := by
  rw [← map_natCast (algebraMap (𝓞 E) E) d]
  exact ord_algebraMap_eq_zero P (natCast_not_mem P hℓ hP hd)
end GlobalTheory.LocalDivisor
