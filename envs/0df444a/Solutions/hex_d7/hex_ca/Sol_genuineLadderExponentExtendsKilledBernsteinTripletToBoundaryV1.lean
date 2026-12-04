-- Prove2me | solution 1 for genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:28:08.661755+00:00
-- url     : https://prove2.me/submissions/515f79fe-c318-4e13-b7f9-34169836da16

import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Set MeasureTheory
open scoped NNReal
set_option autoImplicit false

theorem solution
    (κ : ℂ → ℂ) (η d : ℝ) (ν : Measure ℝ) (hd : 0 ≤ d)
    (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) (ν.restrict (Ioi 0)))
    (hκ : DiffContOnCl ℂ κ {z : ℂ | 0 < z.re})
    (hr : ∀ q : ℝ, 0 < q → κ (q:ℂ) = (η:ℂ) +
      ((d:ℂ)*(q:ℂ) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(q:ℂ)*(x:ℂ))) ∂ν)) :
    ∀ z : ℂ, 0 ≤ z.re → κ z = (η:ℂ) +
      ((d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν) := by
  let B (z : ℂ) := (d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν
  intro z hz
  have heq : κ z - (η:ℂ) = B z := by
    apply complexExponentialSemigroupParameterUniqueV1
    intro t ht
    let a : ℂ := -(t:ℂ)
    have hcos : DiffContOnCl ℂ (fun w => Complex.exp (a*(κ w - (η:ℂ)))) {w : ℂ | 0 < w.re} :=
      ⟨((differentiableOn_const a).mul (hκ.1.sub (differentiableOn_const (η:ℂ)))).cexp,
       (continuousOn_const.mul (hκ.2.sub continuousOn_const)).cexp⟩
    have hB : DiffContOnCl ℂ (fun w => Complex.exp (a*B w)) {w : ℂ | 0 < w.re} := by
      have h := (Kyprianou.Ch02.subordinatorExponentComplexLaplaceAnalyticV1 ν hν d hd t.toNNReal).1
      simpa only [a,B,Real.coe_toNNReal t ht] using h
    apply Kyprianou.Ch06.closedRightHalfPlaneIdentity _ _ hcos hB _ z hz
    intro q hq
    change Complex.exp (a*(κ (q:ℂ)-(η:ℂ))) = Complex.exp (a*B (q:ℂ))
    rw [hr q hq]
    simp only [B,add_sub_cancel_left]
  change κ z = (η:ℂ) + B z
  linear_combination heq
