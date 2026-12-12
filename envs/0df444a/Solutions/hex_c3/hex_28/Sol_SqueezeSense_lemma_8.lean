-- Prove2me | solution 1 for SqueezeSense.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T23:39:29.896461+00:00
-- url     : https://prove2.me/submissions/e25d1a54-6ef7-4654-9961-29154e30e15a

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

/-!
# `SqueezeSense.lemma_8` — sum of `M` independent Gaussians with covariance `V / M`

Top-level `theorem solution` with *exactly* the platform type of
`prove2me_workspace/Theorems/Thm_SqueezeSense_lemma_8.lean`.

The proof is a characteristic-function computation.  Independence gives
`charFun (P.map (∑ i, r i)) = ∏ i, charFun (P.map (r i))`
(`iIndepFun.charFun_map_fun_sum_eq_prod`), each factor is
`exp (⟪t, m i⟫ * I - (t ⬝ᵥ ((1/M) • V) *ᵥ t) / 2)` by `charFun_multivariateGaussian`,
and `M` copies of `(1/M) * (t ⬝ᵥ V *ᵥ t)` sum to `t ⬝ᵥ V *ᵥ t`.  Two finite measures
with the same characteristic function are equal (`Measure.ext_of_charFun`).

No induction on `M` and no use of the platform's `lemma_5` is needed.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace MatrixOrder Matrix

namespace SqueezeSense

/-- Lemma 8 (reduction via marginalisation): for `M ≥ 1`, means `m₁, …, m_M ∈ ℝⁿ` and a positive
semidefinite `V`, independent `r_i ∼ N[m_i, V/M]` satisfy `Σ_i r_i ∼ N[Σ_i m_i, V]`. -/
theorem lemma_8_proof {n M : ℕ} (hM : 1 ≤ M) (m : Fin M → EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : Fin M → Ω → EuclideanSpace ℝ (Fin n))
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r P)
    (hlaw : ∀ i, P.map (r i) = multivariateGaussian (m i) ((1 / (M : ℝ)) • V)) :
    P.map (fun ω => ∑ i, r i ω) = multivariateGaussian (∑ i, m i) V := by
  have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hMne : (M:ℝ) ≠ 0 := ne_of_gt hMpos
  -- characteristic function of `N[μ, c • V]` for `0 ≤ c`
  have key : ∀ (c : ℝ), 0 ≤ c → ∀ (μ : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin n)),
      charFun (multivariateGaussian μ (c • V)) t
        = Complex.exp (↑⟪t, μ⟫ * Complex.I - (↑(c * (t ⬝ᵥ V *ᵥ t)) : ℂ) / 2) := by
    intro c hc μ t
    rw [charFun_multivariateGaussian (hV.smul hc) t, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hmain : ∀ t : EuclideanSpace ℝ (Fin n),
      charFun (P.map (fun ω => ∑ i, r i ω)) t
        = charFun (multivariateGaussian (∑ i, m i) V) t := by
    intro t
    rw [iIndepFun.charFun_map_fun_sum_eq_prod (fun i => (hr i).aemeasurable) hind]
    simp only [Finset.prod_apply]
    have hfac : ∀ i : Fin M, charFun (P.map (r i)) t
        = Complex.exp (↑⟪t, m i⟫ * Complex.I
            - (↑((1 / (M : ℝ)) * (t ⬝ᵥ V *ᵥ t)) : ℂ) / 2) := by
      intro i
      rw [hlaw i]
      exact key (1 / (M : ℝ)) (by positivity) (m i) t
    rw [Finset.prod_congr rfl (fun i _ => hfac i)]
    have hR : charFun (multivariateGaussian (∑ i, m i) V) t
        = Complex.exp (↑⟪t, ∑ i, m i⟫ * Complex.I - (↑(t ⬝ᵥ V *ᵥ t) : ℂ) / 2) := by
      simpa using key 1 zero_le_one (∑ i, m i) t
    rw [hR, ← Complex.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib]
    have hsum1 : (∑ i : Fin M, (↑⟪t, m i⟫ * Complex.I)) = ↑⟪t, ∑ i, m i⟫ * Complex.I := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, inner_sum]
    have hsum2 : (∑ _i : Fin M, ((↑((1 / (M : ℝ)) * (t ⬝ᵥ V *ᵥ t)) : ℂ) / 2))
        = (↑(t ⬝ᵥ V *ᵥ t) : ℂ) / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hMneC : (↑M : ℂ) ≠ 0 := by simpa using hMne
      field_simp
    rw [hsum1, hsum2]
  exact Measure.ext_of_charFun (funext hmain)

end SqueezeSense

open SqueezeSense in
/-- The platform statement of `SqueezeSense.lemma_8`. -/
theorem solution {n M : ℕ} (hM : 1 ≤ M) (m : Fin M → EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : Fin M → Ω → EuclideanSpace ℝ (Fin n))
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r P)
    (hlaw : ∀ i, P.map (r i) = multivariateGaussian (m i) ((1 / (M : ℝ)) • V)) :
    P.map (fun ω => ∑ i, r i ω) = multivariateGaussian (∑ i, m i) V :=
  SqueezeSense.lemma_8_proof hM m V hV P r hr hind hlaw
