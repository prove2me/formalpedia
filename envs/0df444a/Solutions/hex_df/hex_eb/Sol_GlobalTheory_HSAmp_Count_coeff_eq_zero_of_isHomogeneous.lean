-- Prove2me | solution 1 for GlobalTheory.HSAmp.Count.coeff_eq_zero_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:11:45.388496+00:00
-- url     : https://prove2.me/submissions/ecee2499-f54f-48bf-9860-23f6365386cb

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_1f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MonomialCountAndBinomialEstimates
import Definitions.hex_93.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBoundedHomogeneousIntFormFamilies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.Count
namespace GlobalTheory.HSAmp.Count
theorem _root_.solution {D q : ℕ} {P : MvPolynomial (Fin (D + 1)) ℤ}
    (hP : P.IsHomogeneous q) {β : Fin (D + 1) →₀ ℕ} (hβ : β.degree ≠ q) : coeff β P = 0 := by
  by_contra hc
  exact hβ (by rw [Finsupp.degree_eq_weight_one]; exact hP hc)
end GlobalTheory.HSAmp.Count
