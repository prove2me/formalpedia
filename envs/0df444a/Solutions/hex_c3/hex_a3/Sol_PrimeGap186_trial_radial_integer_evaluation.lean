-- Prove2me | solution 1 for PrimeGap186.trial_radial_integer_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:46:34.348728+00:00
-- url     : https://prove2.me/submissions/97557797-b4d6-4077-b3cc-58d81c1bbf26

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 1500000 in
theorem solution (r : ℕ) (b : Fin 11) :
    let D : ℤ := 10*2624989*98304
    let x : ℤ := 10*((r:ℤ)+20)*2742997-9*(2624989*98304)
    let w := fun i : Fin 7 => trialCoefficientInteger b i * D^(6-i.val)
    ((∑ i : Fin 7, w i * x^i.val : ℤ) : ℝ) =
      (10:ℝ)^10 * (D:ℝ)^6 * (trialRadialPolynomial b).eval₂ (Rat.castHom ℝ)
        (((r:ℝ)+20)*(trialMesh:ℝ)-9/10) := by
  intro D x w
  let z := ((r:ℝ)+20)*(trialMesh:ℝ)-9/10
  have hx : (x:ℝ) = D*z := by
    unfold x z D trialMesh
    push_cast
    ring
  unfold trialRadialPolynomial
  rw [Polynomial.ofFn_eq_sum_monomial,Polynomial.eval₂_finsetSum,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval₂_monomial,map_div₀,map_intCast,map_ofNat]
  unfold w
  rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,hx,mul_pow]
  have hp : (D:ℝ)^(6-i.val)*(D:ℝ)^i.val = (D:ℝ)^6 := by
    rw [←pow_add,Nat.sub_add_cancel (by omega : i.val ≤ 6)]
  change _ = _ * (_ * z^i.val)
  rw [←hp]
  ring
