-- Prove2me | Theorems.hex_41.hex_02.Thm_PrimeGap186_trial_grouped_radial_coefficients
-- name    : PrimeGap186.trial_grouped_radial_coefficients
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:47:37.980402+00:00
-- url     : https://prove2.me/theorems/41020699-ce4a-556b-8acd-3a558827b589
-- title:
--   Exact degree-twelve integer coefficients for grouped angular signatures
-- statement:
--   For every radius and multiset of exponents, take all ordered pairs of trial angular signatures adding to that multiset. The degree-twelve integer polynomial formed by grouping the scaled coefficient products by total degree evaluates to the grouped sum of radial products multiplied by the common denominator 10^20 times the twelfth power of the mesh denominator.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_grouped_radial_coefficients (r : ℕ) (s : Multiset ℕ) :
    let D : ℕ := 10*2624989*98304
    let x : ℤ := 10*((r:ℤ)+20)*2742997-9*(2624989*98304)
    let w := fun b (i : Fin 7) => trialCoefficientInteger b i * (D:ℤ)^(6-i.val)
    let f := fun p : Fin 11 × Fin 11 => trialAngularSignature p.1 + trialAngularSignature p.2
    let pairs := Finset.univ.filter (fun p => f p = s)
    let c := fun k : Fin 13 => ∑ p ∈ pairs, ∑ i : Fin 7, ∑ j : Fin 7,
      if (⟨i.val+j.val,by omega⟩ : Fin 13) = k then w p.1 i * w p.2 j else 0
    let C := fun b => (trialRadialPolynomial b).eval₂ (Rat.castHom ℝ)
        (((r:ℝ)+20)*(trialMesh:ℝ)-9/10)
    ((∑ k, c k * x^k.val : ℤ) : ℝ) = ((10^20 * D^12 : ℕ):ℝ) *
      ∑ p ∈ pairs, C p.1 * C p.2 := by sorry

end PrimeGap186
