-- Prove2me | solution 1 for Young.Hybrid.sum_small_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:53:01.762061+00:00
-- url     : https://prove2.me/submissions/0a6d94a4-3b13-4496-aac3-cad590d8a8f2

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
import Theorems.hex_d8.hex_d8.Thm_Young_Hybrid_conductor_liftChar
import Theorems.hex_d8.hex_f9.Thm_Young_Hybrid_coprime_kPart_mul_kCompl
import Theorems.hex_d1.hex_3f.Thm_Young_Hybrid_gcd_conductor_prodChar
import Theorems.hex_c3.hex_e8.Thm_Young_Hybrid_kCompl_ne_zero
import Theorems.hex_61.hex_0d.Thm_Young_Hybrid_kPart_mul_mul_kCompl
import Theorems.hex_85.hex_e8.Thm_Young_Hybrid_kPart_pos
import Theorems.hex_46.hex_95.Thm_Young_Hybrid_mem_primSigma
import Theorems.hex_ee.hex_a6.Thm_Young_Hybrid_sum_char_eq_sum_primitive
import Theorems.hex_89.hex_8c.Thm_Young_Hybrid_sum_prodChar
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

















@[simp] theorem conductor_castChar {m n : ℕ} (h : m = n) (ψ : DirichletCharacter ℂ m) :
    (castChar h ψ).conductor = ψ.conductor := by subst h; rfl

theorem sum_castChar {m n : ℕ} (h : m = n) {β : Type*} [AddCommMonoid β]
    (F : DirichletCharacter ℂ n → β) : ∑ ψ, F ψ = ∑ ψ, F (castChar h ψ) := by
  subst h; rfl

/-- **The size of `θχ`** is `cond χ · r_k`. -/
theorem charSize_eq {q k : ℕ} (hq : q ≠ 0) (hk : k ≠ 0)
    (θ : DirichletCharacter ℂ (kPart q k * k)) (χ : DirichletCharacter ℂ (kCompl q k)) :
    haveI : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
    haveI : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq k⟩
    charSize (castChar (kPart_mul_mul_kCompl hq k) (prodChar θ χ)) = χ.conductor * kPart q k := by
  have : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
  have : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq k⟩
  rw [charSize, conductor_castChar, gcd_conductor_prodChar (coprime_kPart_mul_kCompl q k)]







end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The characters of `S_{≤Y}`**: for `q, k ≥ 1`,
`∑_{ψ mod qk, size ψ ≤ Y} F(ψ) = ∑_{θ mod r_k k} ∑_{q'* ∣ q'} ∑*_{χ* mod q'*} 1[q'* r_k ≤ Y] F(θ χ*)`,
where `χ*` is lifted to level `q'`. -/
theorem solution {q k : ℕ} (hq : q ≠ 0) (hk : k ≠ 0) (Y : ℝ) {β : Type*} [AddCommMonoid β]
    (F : DirichletCharacter ℂ (q * k) → β) :
    haveI : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
    ∑ ψ with (charSize ψ : ℝ) ≤ Y, F ψ =
      ∑ θ : DirichletCharacter ℂ (kPart q k * k), ∑ x ∈ primSigma (kCompl q k),
        if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then
          F (castChar (kPart_mul_mul_kCompl hq k) (prodChar θ (liftChar (kCompl q k) x)))
        else 0 := by
  have : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
  have : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq k⟩
  rw [sum_filter, sum_castChar (kPart_mul_mul_kCompl hq k),
    sum_prodChar (coprime_kPart_mul_kCompl q k)]
  refine sum_congr rfl fun θ _ ↦ ?_
  rw [sum_char_eq_sum_primitive]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := mem_primSigma.1 hx
  rw [charSize_eq hq hk, conductor_liftChar hx'.1.1 hx'.2]
