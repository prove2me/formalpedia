-- Prove2me | solution 1 for Young.Hybrid.mem_pairs_le_floor
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:35.815243+00:00
-- url     : https://prove2.me/submissions/f239a1dc-02e5-484c-9eef-b2ff91d37aad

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
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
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

theorem solution {M : ℝ} {x : ℕ × ℕ} (hx : x ∈ pairs M) :
    1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ ⌊M⌋₊ := by
  obtain ⟨ha, hb, hab⟩ := mem_pairs hx
  refine ⟨Nat.one_le_iff_ne_zero.2 (by positivity), Nat.le_floor ?_⟩
  push_cast; exact hab
