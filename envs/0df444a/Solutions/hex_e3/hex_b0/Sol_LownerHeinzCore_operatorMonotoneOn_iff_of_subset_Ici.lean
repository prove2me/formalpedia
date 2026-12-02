-- Prove2me | solution 1 for LownerHeinzCore.operatorMonotoneOn_iff_of_subset_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:25.346742+00:00
-- url     : https://prove2.me/submissions/96198d6f-fa54-4dc0-9b57-8350c041a25c

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Theorems.hex_84.hex_fe.Thm_LownerHeinzCore_nonneg_of_spectrum_subset_Ici

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution {s : Set ℝ} (hs : s ⊆ Set.Ici (0 : ℝ))
    (f : ℝ → ℝ) :
    OperatorMonotoneOn (𝓐 := 𝓐) s f ↔
      ∀ ⦃A B : 𝓐⦄, 0 ≤ A → 0 ≤ B → B ≤ A →
        spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → cfcR f B ≤ cfcR f A := by
  constructor
  · intro h A B hA0 hB0 hBA hsA hsB
    exact h (IsSelfAdjoint.of_nonneg hA0) (IsSelfAdjoint.of_nonneg hB0) hBA hsA hsB
  · intro h A B hA hB hBA hsA hsB
    exact h (nonneg_of_spectrum_subset_Ici hA (hsA.trans hs))
      (nonneg_of_spectrum_subset_Ici hB (hsB.trans hs)) hBA hsA hsB
end LownerHeinzCore
