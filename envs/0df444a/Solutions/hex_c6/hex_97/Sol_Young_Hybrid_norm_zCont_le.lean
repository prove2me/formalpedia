-- Prove2me | solution 1 for Young.Hybrid.norm_zCont_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:14:19.705631+00:00
-- url     : https://prove2.me/submissions/396ffb0c-5e6b-4bed-b68b-5bb907541de7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_66.hex_93.Thm_Young_Hybrid_norm_deltaFac_le
import Theorems.hex_f7.hex_29.Thm_Young_Hybrid_norm_eProd_le
import Theorems.hex_9f.hex_b3.Thm_Young_Hybrid_norm_nuFac_le
import Theorems.hex_2f.hex_cb.Thm_Young_Hybrid_norm_riemannZeta_le
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/





















/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



















/-! ### The coefficients and the finite correction factors -/









































/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

/-- **Lemma 5.1, the bound**: for `Re s ≥ ε > 0` and `s ≠ 1`,
`|zCont c d s| ≤ K (1/|s - 1| + 1 + |s|) c^ε d^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ, c ≠ 0 → d ≠ 0 → ∀ s : ℂ, ε ≤ s.re → s ≠ 1 →
      ‖zCont c d s‖ ≤ K * (‖s - 1‖⁻¹ + 1 + ‖s‖) * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := norm_eProd_le hε
  obtain ⟨K₁, hK₁, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := norm_deltaFac_le hε
  set C' := max C 1
  refine ⟨(1 + 1 / ε) * C' * K₁ * K₂, by positivity, fun c d hc hd s hs h1 ↦ ?_⟩
  have hz := norm_riemannZeta_le hε hs h1
  have hz' : ‖riemannZeta s‖ ≤ (1 + 1 / ε) * (‖s - 1‖⁻¹ + 1 + ‖s‖) := by
    refine hz.trans ?_
    have h0 : 0 ≤ ‖s - 1‖⁻¹ := by positivity
    have h0' : 0 ≤ ‖s‖ := norm_nonneg _
    have : ‖s‖ / ε = (1 / ε) * ‖s‖ := by ring
    rw [this]
    have h1e : 0 ≤ 1 / ε := by positivity
    nlinarith [mul_nonneg h1e h0]
  have hP : ‖eProd s‖ ≤ C' := (hC s hs).trans (le_max_left _ _)
  rw [zCont, norm_mul, norm_mul, norm_mul]
  calc ‖riemannZeta s‖ * ‖eProd s‖ * ‖nuFac c s‖ * ‖deltaFac c d s‖
      ≤ ((1 + 1 / ε) * (‖s - 1‖⁻¹ + 1 + ‖s‖)) * C' * (K₁ * (c : ℝ) ^ ε) * (K₂ * (d : ℝ) ^ ε) := by
        gcongr
        · exact h₁ c hc s hs
        · exact h₂ c d hd s hs
    _ = (1 + 1 / ε) * C' * K₁ * K₂ * (‖s - 1‖⁻¹ + 1 + ‖s‖) * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by ring
