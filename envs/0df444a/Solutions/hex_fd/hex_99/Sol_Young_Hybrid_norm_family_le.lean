-- Prove2me | solution 1 for Young.Hybrid.norm_family_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:05:08.64586+00:00
-- url     : https://prove2.me/submissions/7ebc9bf8-4b44-4c1b-8fec-e5c873ed79ac

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_6a.hex_9f.Thm_Young_Hybrid_continuous_orthG
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
import Theorems.hex_97.hex_f0.Thm_Young_Hybrid_norm_orth_wHat_le
import Theorems.hex_1e.hex_e5.Thm_Young_Hybrid_sum_orthG_twist
import Mathlib

/-!
# Bilinear orthogonality (blueprint, Prop. 5.3, bounding the shifted integral)

Once the `δ`-factor is separated (`DeltaSep`), each piece of the shifted integral `S'_{≤Y}` is a
bilinear form `Σ_{x, y} 1[orth] A_x \bar{B_y} W(log(x₁y₂/(y₁x₂)))` with coefficients `A` and `B`
that depend on one pair each. This file turns such a form back into sums of `|Σ A λ|²`:

* `sum_lam1_bilin`: polarized orthogonality,
  `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})} = φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL}`.
* `norm_orth_bilin_le`: hence `φ(m) |Σ 1[orth] A \bar B e^{itL}| ≤ ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `integral_w_mul_le`: the weight `w(|t|/T)` lives on `T/4 < |t| < 2T`, which is covered by the
  three dyadic ranges of heights `T/2`, `T` and `2T`.
* `norm_orth_wHat_le`: the `t`-integrated form, `φ(m) |Σ 1[orth] A \bar B W| ≤ B_w Σ_{U} ∫_U G`
  with `G = ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `lam1_twist`: a primitive `χ` absorbed into the coefficients turns `λ_ψ` into `λ_{χψ}`, the
  form summed in `youngSum`.
* `norm_family_le`: summed over the primitive `χ` of modulus `q ∈ moduli R ℓ`, with weights
  `|κ_q| ≤ K`, the bilinear forms are at most `K B_w Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A +
  Δ-form of A')` at `(R, ℓ, U, N)`. This is the Cauchy–Schwarz step of Prop. 5.3: no gcd
  parametrisation is needed.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

























/-- `∫_U Σ_x ½(orthG(Aχ) + orthG(A'χ)) = ½(youngSum A + youngSum A')`. -/
theorem integral_sum_orthG (R : ℝ) (ℓ : ℕ) (U N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    ∑ x ∈ primFam R ℓ, ∫ t in dyadic U,
        (orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2 =
      (youngSum allΘ R ℓ U N A + youngSum allΘ R ℓ U N A') / 2 := by
  have hc : ∀ x, Continuous fun t ↦ (orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2 :=
    fun x ↦ ((continuous_orthG _ _ _).add (continuous_orthG _ _ _)).div_const 2
  rw [← integral_finsetSum _ fun x _ ↦ integrableOn_dyadic (hc x) U]
  simp_rw [← sum_div, sum_add_distrib, sum_orthG_twist]
  rw [integral_div, integral_add (integrableOn_dyadic (continuous_famG _ _ _ _) U)
    (integrableOn_dyadic (continuous_famG _ _ _ _) U)]
  rfl



end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The bilinear family bound**: for `|κ_c| ≤ K` and `w ≤ B`,
`φ(ℓ) |Σ_{q ∈ moduli R ℓ} Σ*_χ κ_q Σ_{x, y} 1[orth mod ℓ] A_xχ \bar{A'_yχ} W_T(L)|` is at most
`K B Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A + Δ-form of A')` at `(R, ℓ, U, N)`. -/
theorem solution (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (R N : ℝ) (κ : ℕ → ℂ) {K : ℝ} (hκ : ∀ c, ‖κ c‖ ≤ K) (A A' : ℕ × ℕ → ℂ) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v)
        else 0‖ ≤
      K * B * ((youngSum allΘ R ℓ (T / 2) N A + youngSum allΘ R ℓ (T / 2) N A') / 2 +
        (youngSum allΘ R ℓ T N A + youngSum allΘ R ℓ T N A') / 2 +
        (youngSum allΘ R ℓ (2 * T) N A + youngSum allΘ R ℓ (2 * T) N A') / 2) := by
  have : NeZero ℓ := ⟨by omega⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hφ : (0 : ℝ) ≤ ℓ.totient := Nat.cast_nonneg _
  rw [← integral_sum_orthG, ← integral_sum_orthG, ← integral_sum_orthG, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [norm_mul]
  have h := norm_orth_wHat_le w hT hB (m := ℓ) N (twist A x) (twist A' x)
  calc (ℓ.totient : ℝ) * (‖κ x.1‖ * _) = ‖κ x.1‖ * ((ℓ.totient : ℝ) * _) := by ring
    _ ≤ K * (B * _) := mul_le_mul (hκ _) h (by positivity) hK
    _ = _ := by ring
