-- Prove2me | solution 1 for Young.Hybrid.sum_theta_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:43:05.977502+00:00
-- url     : https://prove2.me/submissions/5c2fb462-bf44-4243-95f3-731474b35d9c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_ad.hex_a7.Thm_Young_Hybrid_prodChar_apply
import Theorems.hex_f3.hex_78.Thm_Young_Hybrid_sum_norm_sq_lam1
import Mathlib

/-!
# The characters of `S_{≤Y}` (blueprint, Prop. 5.3, first step)

Write `q = r_k q'` with `r_k = kPart q k` and `q' = kCompl q k`. By CRT each `ψ mod qk` is `θχ`
with `θ mod r_k k` and `χ mod q'`, and `χ` is the lift of a unique primitive `χ*` mod a divisor
`q'* ∣ q'`. The size of `ψ` is `charSize ψ = q'* r_k`.

* `gcd_conductor_prodChar`: `(cond(θχ), q') = cond χ` when the levels are coprime.
* `charSize_eq`: `charSize (θχ) = cond χ · r_k`.
* `sum_small_eq`: `∑_{ψ mod qk, size ≤ Y} F(ψ) = ∑_θ ∑_{q'* ∣ q'} ∑*_{χ* mod q'*} 1[q'* r_k ≤ Y] F(θ χ*)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid















@[simp] theorem castChar_apply {m n : ℕ} (h : m = n) (ψ : DirichletCharacter ℂ m) (a : ℕ) :
    castChar h ψ a = ψ a := by subst h; rfl









theorem lam1_castChar_prodChar {m A B : ℕ} (h : A * B = m) (θ : DirichletCharacter ℂ A)
    (χ : DirichletCharacter ℂ B) (t : ℝ) (p : ℕ × ℕ) :
    lam1 (castChar h (prodChar θ χ)) t p = lam1 θ t p * (χ p.1 * conj (χ p.2)) := by
  simp only [lam1, castChar_apply, prodChar_apply, map_mul]
  ring



end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The `θ`-sum**: orthogonality mod `A` with the coefficients `α_x χ(x₁) \bar χ(x₂)`. -/
theorem solution {m A B : ℕ} [NeZero A] (h : A * B = m) (χ : DirichletCharacter ℂ B)
    (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ((∑ θ : DirichletCharacter ℂ A,
        ‖∑ p ∈ pairs N, α p * lam1 (castChar h (prodChar θ χ)) t p‖ ^ 2 : ℝ) : ℂ) =
      (A.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if Nat.Coprime (y.1 * x.2) A ∧ ((x.1 * y.2 : ℕ) : ZMod A) = (y.1 * x.2 : ℕ) then
          (α x * (χ x.1 * conj (χ x.2))) * conj (α y * (χ y.1 * conj (χ y.2))) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0 := by
  rw [← sum_norm_sq_lam1 (m := A) N t fun p ↦ α p * (χ p.1 * conj (χ p.2))]
  congr 1
  refine sum_congr rfl fun θ _ ↦ ?_
  congr 2
  refine sum_congr rfl fun p _ ↦ ?_
  rw [lam1_castChar_prodChar]
  ring
