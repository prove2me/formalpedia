-- Prove2me | solution 1 for Young.Hybrid.bilin_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:44:58.171197+00:00
-- url     : https://prove2.me/submissions/78bd36f8-6846-4453-842f-9f8ebc9ad046

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_5d.hex_69.Thm_Young_Hybrid_coprime_indicator
import Theorems.hex_f6.hex_4d.Thm_Young_Hybrid_mem_pairs_le_floor
import Mathlib

/-!
# Young's Lemma 5.4: removing the coprimality `(a₁b₁, a₂b₂) = 1`

For coefficients `γ⁽¹⁾, γ⁽²⁾` on the pairs of size `M`, Young's Lemma 5.4 bounds

`S_γ = ∫ ∑_q ∑*_χ ∑_θ |∑_{(a₁b₁, a₂b₂) = 1} γ⁽¹⁾_{a₁,b₁} γ⁽²⁾_{a₂,b₂} λ_{χθ,t}(a₁, b₁) \bar{λ_{χθ,t}(a₂, b₂)}| dt`

by `Δ(Q, k, T, M)` times the norms of the `γ⁽ⁱ⁾`. Young's proof: detect `(a₁b₁, a₂b₂) = 1` by
Möbius inversion, so the sum factors as `∑_e μ(e) A₁(e) \bar{A₂(e)}`, and use
`|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`. We use a single Möbius variable `e ∣ (a₁b₁, a₂b₂)` (Young uses four);
the loss is the divisor function, which the divisor bound makes `≪ M^ε`.

`lemma54`: `S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)` when `Δ_Θ(Q, k, T, M) ≤ D`,
for every selection `Θ`. We use the dyadic range `T/2 ≤ |t| ≤ T` of our norms (Young prints
`[-T, T]` here, a harmless mismatch: cover `[-T, T]` dyadically).
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid



















variable {Θ : ThetaSel}









end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid

/-- **Möbius inversion (5.24).** -/
theorem solution (M : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) :
    bilin M γ₁ γ₂ L = ∑ e ∈ range (⌊M⌋₊ + 1), (μ e : ℂ) *
      ((∑ x ∈ pairs M, divCoeff e γ₁ x * L x) *
        ∑ y ∈ pairs M, divCoeff e γ₂ y * (starRingEnd ℂ) (L y)) := by
  classical
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  unfold bilin
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hm1, hmB⟩ := mem_pairs_le_floor hx
  calc (if Nat.Coprime (x.1 * x.2) (y.1 * y.2) then γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))
        else 0)
      = (∑ e ∈ range (⌊M⌋₊ + 1), (μ e : ℂ) * ((if e ∣ x.1 * x.2 then 1 else 0) *
          (if e ∣ y.1 * y.2 then 1 else 0))) *
          (γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))) := by
        rw [coprime_indicator hm1 hmB]
        split_ifs <;> simp
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun e _ ↦ ?_
        unfold divCoeff
        split_ifs <;> ring
