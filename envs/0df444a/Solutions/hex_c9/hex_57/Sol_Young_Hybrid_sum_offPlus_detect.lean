-- Prove2me | solution 1 for Young.Hybrid.sum_offPlus_detect
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:14:17.787833+00:00
-- url     : https://prove2.me/submissions/9698bac4-6abe-4c69-a77c-a3161594ce34

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Theorems.hex_20.hex_e2.Thm_Young_Hybrid_offPlus_summand_eq
import Theorems.hex_ad.hex_99.Thm_Young_Hybrid_sum_offPlus_eq
import Theorems.hex_41.hex_a8.Thm_Young_Hybrid_sum_pairs_gcd_eq
import Mathlib

/-!
# Character detection in `O₊` (blueprint, Prop. 5.5, Step 6)

After the divisor switch (`sum_offPlus_eq`), the pair `(x, y)` enters through
`m₁ = a₁b₂/g`, `m₂ = a₂b₁/g` and the condition `dkr ∣ D = m₁ − m₂`. Since `(m₁, m₂) = 1`, the
condition is detected exactly by all characters mod `ℓ = dkr`, with no coprimality side terms:
`1[ℓ ∣ m₁ − m₂] = φ(ℓ)⁻¹ ∑_{χ mod ℓ} χ(m₁) \bar χ(m₂)` (`dvd_sub_detect`).

With `g₁ = (a₁, a₂)`, `g₂ = (b₁, b₂)` we have `g = g₁g₂`, `m₁ = (a₁/g₁)(b₂/g₂)` and
`m₂ = (a₂/g₁)(b₁/g₂)` (`crossGcd_eq`, `cross_div_eq`). The summand of `O₊` is then a function
`sInfF g₁ g₂ x y` of the gcds, evaluated at the true gcds (`offPlus_summand_eq`), and the Möbius
step of `SInftyGcd` frees `g₁, g₂` from `x, y` (`sum_offPlus_detect`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid























end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **`O₊` after character detection, with the gcds freed**: under the coprimality reduction,
`∑_q w(q/Q) qk O₊(qk) = ∑_{g₁,g₂,e₁,e₂} μ(e₁)μ(e₂) ∑_{x,y} 1[g₁e₁ ∣ a₁, a₂; g₂e₂ ∣ b₁, b₂]
  sInfF(g₁, g₂, x, y)`. -/
theorem solution (w : YWeight) {Q T N : ℝ} (hQ : 0 < Q) {k B : ℕ} (hk : k ≠ 0)
    (α : ℕ × ℕ → ℂ) (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0)
    (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α =
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            sInfF w Q T k B α g₁ g₂ x y
          else 0 := by
  rw [sum_offPlus_eq w hQ hk α hα, ← sum_pairs_gcd_eq N
    (fun g₁ g₂ x y ↦ sInfF w Q T k B α g₁ g₂ x y)]
  exact sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ offPlus_summand_eq w hk α hNB hx hy
