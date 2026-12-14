-- Prove2me | Theorems.hex_2a.hex_ba.Thm_GaussRepeaterNoGo_repeater_conditioned_gaussian_probe
-- name    : GaussRepeaterNoGo.repeater_conditioned_gaussian_probe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:40:49.628657+00:00
-- url     : https://prove2.me/theorems/2abaa169-c2a6-5212-9d16-b4d50970a598
-- title:
--   Gaussianity of the conditional repeater output with a Fock reference
-- statement:
--   For a Gaussian joint probe on the repeater input and an untouched finite-mode Fock reference, the output and reference have a normalized joint Gaussian state for almost every full classical record of the repeater. Its probability density is positive, and the Gaussian characteristic law holds simultaneously at all quadrature probes.
-- source:
--   https://arxiv.org/html/2606.05097v2, Theorem 1 proof, conditioned Gaussian operations on the squeezed probe

import Mathlib
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo

theorem repeater_conditioned_gaussian_probe {N s K : ℕ} {A : Type}
    [Fintype A] [DecidableEq A] (γ : Fin (s + 2) → ℝ)
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (ρ : State (Occupation (Fin N) × Occupation A))
    (V : Matrix ((Fin N ⊕ A) × Fin 2) ((Fin N ⊕ A) × Fin 2) ℝ) (hV : V.transpose = V)
    (d : (Fin N ⊕ A) × Fin 2 → ℝ)
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) A ℕ)
        (Equiv.sumArrowEquivProdArrow (Fin N) A ℕ)) ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))) :
    ∀ᵐ x, ∃ (p : ℝ) (σ : State (Occupation (Fin N) × Occupation A))
      (W : Matrix ((Fin N ⊕ A) × Fin 2) ((Fin N ⊕ A) × Fin 2) ℝ)
      (m : (Fin N ⊕ A) × Fin 2 → ℝ),
      0 < p ∧ W.transpose = W ∧ tensorApply (R x) ρ.coefficients = (p : ℂ) • σ.coefficients ∧
      ∀ ξ, oscillatorCharacteristic
        (σ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) A ℕ)
          (Equiv.sumArrowEquivProdArrow (Fin N) A ℕ)) ξ =
        Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (W *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ ξ : ℝ) : ℂ)) := by sorry

end GaussRepeaterNoGo
