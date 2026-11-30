-- Prove2me | solution 1 for GlobalTheory.PicDiv.coeff_mul_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:21:31.917926+00:00
-- url     : https://prove2.me/submissions/f0f03a62-e279-48a6-b7d7-b047f3460fdd

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_09.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibniz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]
namespace GlobalTheory.PicDiv
theorem _root_.solution {n : ℕ} {φ φ' ψ ψ' : PowerSeries R}
    (h₁ : ∀ m ≤ n, PowerSeries.coeff m φ = PowerSeries.coeff m φ')
    (h₂ : ∀ m ≤ n, PowerSeries.coeff m ψ = PowerSeries.coeff m ψ') :
    PowerSeries.coeff n (φ * ψ) = PowerSeries.coeff n (φ' * ψ') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h₁ _ (by omega), h₂ _ (by omega)]
end GlobalTheory.PicDiv
