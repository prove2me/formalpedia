-- Prove2me | solution 1 for UniformKIV.bootstrap_hilbert_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:43.292113+00:00
-- url     : https://prove2.me/submissions/5ecac04e-2a96-454d-8d91-ee13add274e2

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_f7.hex_64.Thm_UniformKIV_bootstrap_abstract_bound
import Theorems.hex_ce.hex_31.Thm_UniformKIV_bootstrap_cov_estimation
import Theorems.hex_34.hex_b2.Thm_UniformKIV_finite_rank_tail
import Theorems.hex_a3.hex_fe.Thm_UniformKIV_gaussian_sq_norm_eq

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

universe u

namespace UniformKIV.BGC

/-- Rate algebra: the abstract bound is dominated by `60 L^{3/2} (m^{1/4} Q^{1/4} + σ(m))`. -/
theorem alg (L a σ0 σm n m k D1 T t F : ℝ) (hL : 1 ≤ L) (ha : 0 ≤ a) (hσ0 : 0 ≤ σ0)
    (hσm : 0 ≤ σm) (hn : 1 ≤ n) (hk0 : 0 ≤ k) (hkm : k ≤ m) (hm : 1 ≤ m)
    (hD1 : D1 ≤ 3 * a * σ0 * Real.sqrt (L / n) + 26 * a ^ 2 * L / n + 32 * a ^ 2 * L ^ 2 / n ^ 2)
    (hT0 : 0 ≤ T) (ht0 : 0 ≤ t) (hD0 : 0 ≤ D1)
    (hT : T ≤ t + 3 * a * Real.sqrt (t * L / n) + 4 * a ^ 2 * L / n)
    (ht : t ≤ σm ^ 2 + a ^ 2 / n) (hF0 : 0 ≤ F) (hF : F ≤ 5 * Real.sqrt L) :
    F * (k ^ ((1 : ℝ) / 4) * Real.sqrt D1 + Real.sqrt T + Real.sqrt t) ≤
      60 * L ^ ((3 : ℝ) / 2) * (m ^ ((1 : ℝ) / 4) *
        (a ^ 2 * σ0 ^ 2 / n + a ^ 4 / n ^ 2) ^ ((1 : ℝ) / 4) + σm) := by
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a ^ 2 * σ0 ^ 2 / n + a ^ 4 / n ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt Q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt r := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have hqq : q ^ 2 = r := by rw [hq, Real.sq_sqrt hr0]
  have hrr : r ^ 2 = Q := by rw [hr, Real.sq_sqrt hQ0]
  have hQq : Q ^ ((1 : ℝ) / 4) = q := by
    rw [hq, hr, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hQ0]; norm_num
  have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  -- a σ0 / √n ≤ r and a² / n ≤ r and a / √n ≤ q
  have h1 : a * σ0 / Real.sqrt n ≤ r := by
    rw [hr]; apply Real.le_sqrt_of_sq_le
    rw [div_pow, hsn, hQ, mul_pow]
    have : 0 ≤ a ^ 4 / n ^ 2 := by positivity
    linarith
  have h2 : a ^ 2 / n ≤ r := by
    rw [hr]; apply Real.le_sqrt_of_sq_le
    rw [div_pow, hQ, ← pow_mul]
    have : 0 ≤ a ^ 2 * σ0 ^ 2 / n := by positivity
    norm_num; linarith
  have h3 : a / Real.sqrt n ≤ q := by
    rw [hq]; apply Real.le_sqrt_of_sq_le
    rw [div_pow, hsn]; exact h2
  have hsL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith), sq]; exact le_mul_of_one_le_left hL0.le hL
  have hsL1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL
  have hLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL0.le hL
  -- bound on D1
  have hD1' : D1 ≤ (8 * L * q) ^ 2 := by
    have e1 : 3 * a * σ0 * Real.sqrt (L / n) = 3 * Real.sqrt L * (a * σ0 / Real.sqrt n) := by
      rw [Real.sqrt_div hL0.le]; field_simp
    have e2 : 32 * a ^ 2 * L ^ 2 / n ^ 2 ≤ 32 * L ^ 2 * (a ^ 2 / n) := by
      rw [show 32 * L ^ 2 * (a ^ 2 / n) = 32 * a ^ 2 * L ^ 2 / n by ring]
      apply div_le_div_of_nonneg_left (by positivity) hn0; nlinarith
    have hsLL : Real.sqrt L ≤ L ^ 2 := hsL.trans hLL
    have hA : 3 * Real.sqrt L * (a * σ0 / Real.sqrt n) ≤ 3 * L ^ 2 * r := by
      have := mul_le_mul hsLL h1 (by positivity) (by positivity)
      calc 3 * Real.sqrt L * (a * σ0 / Real.sqrt n) = 3 * (Real.sqrt L * (a * σ0 / Real.sqrt n)) := by ring
        _ ≤ 3 * (L ^ 2 * r) := by linarith
        _ = 3 * L ^ 2 * r := by ring
    have hB : 26 * a ^ 2 * L / n ≤ 26 * L ^ 2 * r := by
      have := mul_le_mul hLL h2 (by positivity) (by positivity)
      rw [show 26 * a ^ 2 * L / n = 26 * (L * (a ^ 2 / n)) by ring,
        show 26 * L ^ 2 * r = 26 * (L ^ 2 * r) by ring]; linarith
    have hC : 32 * L ^ 2 * (a ^ 2 / n) ≤ 32 * L ^ 2 * r := by
      have : 0 ≤ L ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left h2 this
      rw [show 32 * L ^ 2 * (a ^ 2 / n) = 32 * (L ^ 2 * (a ^ 2 / n)) by ring,
        show 32 * L ^ 2 * r = 32 * (L ^ 2 * r) by ring]; linarith
    rw [mul_pow, mul_pow, hqq]
    have : (8 : ℝ) ^ 2 * L ^ 2 * r = 64 * L ^ 2 * r := by norm_num
    rw [this]
    have : 0 ≤ L ^ 2 * r := by positivity
    linarith
  have hsD : Real.sqrt D1 ≤ 8 * L * q := by
    rw [Real.sqrt_le_left (by positivity)]; exact hD1'
  -- bound on t and T
  obtain ⟨y, hy⟩ : ∃ y, y = a ^ 2 * L / n := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hay : a ^ 2 / n ≤ y := by
    rw [hy, show a ^ 2 * L / n = L * (a ^ 2 / n) by ring]
    exact le_mul_of_one_le_left (by positivity) hL
  have hyq : y ≤ L * q ^ 2 := by
    rw [hy, show a ^ 2 * L / n = L * (a ^ 2 / n) by ring, hqq]
    exact mul_le_mul_of_nonneg_left h2 hL0.le
  have hamgm : 3 * a * Real.sqrt (t * L / n) ≤ t + 9 / 4 * y := by
    obtain ⟨p, hp⟩ : ∃ p, p = Real.sqrt t := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = a * Real.sqrt (L / n) := ⟨_, rfl⟩
    have hp2 : p ^ 2 = t := by rw [hp, Real.sq_sqrt ht0]
    have hw2 : w ^ 2 = y := by
      rw [hw, mul_pow, Real.sq_sqrt (by positivity), hy]; ring
    have e0 : 3 * a * Real.sqrt (t * L / n) = 3 * (p * w) := by
      rw [hp, hw, mul_div_assoc, Real.sqrt_mul ht0]; ring
    have e : (p - 3 / 2 * w) ^ 2 = p ^ 2 - 3 * (p * w) + 9 / 4 * w ^ 2 := by ring
    have := sq_nonneg (p - 3 / 2 * w)
    rw [e, hp2, hw2] at this
    rw [e0]; linarith
  have hT' : T ≤ 2 * σm ^ 2 + 9 * y := by
    have e2 : 4 * a ^ 2 * L / n = 4 * y := by rw [hy]; ring
    rw [e2] at hT
    linarith
  have hsT : Real.sqrt T ≤ 2 * σm + 3 * L * q := by
    rw [Real.sqrt_le_left (by positivity)]
    have h9 : 9 * y ≤ 9 * (L ^ 2 * q ^ 2) := by
      have := mul_le_mul_of_nonneg_right hLL (sq_nonneg q)
      linarith
    have e : (2 * σm + 3 * L * q) ^ 2 = 4 * σm ^ 2 + 12 * (σm * (L * q)) + 9 * (L ^ 2 * q ^ 2) := by
      ring
    have : 0 ≤ σm * (L * q) := mul_nonneg hσm (mul_nonneg hL0.le hq0)
    have := sq_nonneg σm
    rw [e]; linarith
  have hst : Real.sqrt t ≤ σm + q := by
    rw [Real.sqrt_le_left (by positivity)]
    have hqa : a ^ 2 / n ≤ q ^ 2 := by rw [hqq]; exact h2
    have e : (σm + q) ^ 2 = σm ^ 2 + 2 * (σm * q) + q ^ 2 := by ring
    have : 0 ≤ σm * q := mul_nonneg hσm hq0
    rw [e]; linarith
  have hk : k ^ ((1 : ℝ) / 4) ≤ m ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hk0 hkm (by norm_num)
  have hm1 : 1 ≤ m ^ ((1 : ℝ) / 4) := Real.one_le_rpow hm (by norm_num)
  have hk0' : 0 ≤ k ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hk0 _
  have hS : k ^ ((1 : ℝ) / 4) * Real.sqrt D1 + Real.sqrt T + Real.sqrt t ≤
      12 * L * (m ^ ((1 : ℝ) / 4) * q + σm) := by
    have e1 : k ^ ((1 : ℝ) / 4) * Real.sqrt D1 ≤ m ^ ((1 : ℝ) / 4) * (8 * L * q) :=
      mul_le_mul hk hsD (Real.sqrt_nonneg _) (by linarith)
    have hmq : L * q ≤ L * (m ^ ((1 : ℝ) / 4) * q) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hq0 hm1) hL0.le
    have hq1 : q ≤ L * q := le_mul_of_one_le_left hq0 hL
    have hs1 : σm ≤ L * σm := le_mul_of_one_le_left hσm hL
    have e2 : m ^ ((1 : ℝ) / 4) * (8 * L * q) = 8 * (L * (m ^ ((1 : ℝ) / 4) * q)) := by ring
    have e3 : 12 * L * (m ^ ((1 : ℝ) / 4) * q + σm) =
        12 * (L * (m ^ ((1 : ℝ) / 4) * q)) + 12 * (L * σm) := by ring
    have e4 : 3 * L * q = 3 * (L * q) := by ring
    rw [e3]; rw [e2] at e1; rw [e4] at hsT
    linarith
  have hL32 : L ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL0.le (by norm_num)]; norm_num
  rw [← hQ, hQq, hL32]
  have hS0 : 0 ≤ k ^ ((1 : ℝ) / 4) * Real.sqrt D1 + Real.sqrt T + Real.sqrt t := by positivity
  calc F * (k ^ ((1 : ℝ) / 4) * Real.sqrt D1 + Real.sqrt T + Real.sqrt t)
      ≤ (5 * Real.sqrt L) * (12 * L * (m ^ ((1 : ℝ) / 4) * q + σm)) :=
        mul_le_mul hF hS hS0 (by positivity)
    _ = 60 * (L * Real.sqrt L) * (m ^ ((1 : ℝ) / 4) * q + σm) := by ring

end UniformKIV.BGC

namespace UniformKIV.BGC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outer_apply' (x y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma eig_nonneg (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (s : ℕ) : 0 ≤ eigenvalue A s :=
  Real.iInf_nonneg fun _ => Real.iSup_nonneg fun x => hA x

lemma lwSq_nonneg (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (m : ℕ) : 0 ≤ localWidthSq A m :=
  tsum_nonneg fun s => by split_ifs; exacts [eig_nonneg A hA s, le_rfl]

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

lemma int_outer_f {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {f : Ω → E}
    (hf : AEStronglyMeasurable f ρ) (hint2 : Integrable (fun x => ‖f x‖ ^ 2) ρ) :
    Integrable (fun x => outer (f x) (f x)) ρ := by
  have hm : AEStronglyMeasurable (fun x => outer (f x) (f x)) ρ :=
    continuous_outer.comp_aestronglyMeasurable (hf.prodMk hf)
  refine hint2.mono' hm (Filter.Eventually.of_forall fun x => ?_)
  exact (norm_outer_le _ _).trans (by rw [sq])

lemma quad2_f {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {f : Ω → E}
    (hf : AEStronglyMeasurable f ρ) (hint2 : Integrable (fun x => ‖f x‖ ^ 2) ρ) (h g : E) :
    ⟪h, (∫ x, outer (f x) (f x) ∂ρ) g⟫_ℝ = ∫ x, ⟪h, f x⟫_ℝ * ⟪g, f x⟫_ℝ ∂ρ := by
  have hint := int_outer_f ρ hf hint2
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun x => outer (f x) (f x) g) ρ :=
    (ContinuousLinearMap.apply ℝ E g).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext x
  rw [outer_apply', inner_smul_right, real_inner_comm g (f x), mul_comm]

/-- The residual of the projection onto the span of an orthonormal family. -/
noncomputable def res {k : ℕ} (v : Fin k → E) (x : E) : E := x - ∑ j, ⟪v j, x⟫_ℝ • v j

lemma res_cont {k : ℕ} (v : Fin k → E) : Continuous (res v) := by
  unfold res; fun_prop

lemma res_symm {k : ℕ} (v : Fin k → E) (x y : E) : ⟪res v x, y⟫_ℝ = ⟪x, res v y⟫_ℝ := by
  simp only [res, inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm x (v j)]; ring

lemma res_norm_le {k : ℕ} (v : Fin k → E) (hv : Orthonormal ℝ v) (x : E) :
    ‖res v x‖ ≤ (1 + k) * ‖x‖ := by
  unfold res
  have hs : ‖∑ j, ⟪v j, x⟫_ℝ • v j‖ ≤ k * ‖x‖ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖⟪v j, x⟫_ℝ • v j‖ ≤ ‖x‖ := fun j _ => by
      rw [norm_smul, hv.1 j, mul_one, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hv.1 j, one_mul])
    refine (Finset.sum_le_sum this).trans ?_
    simp
  calc ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ≤ ‖x‖ + ‖∑ j, ⟪v j, x⟫_ℝ • v j‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + k * ‖x‖ := by linarith
    _ = (1 + k) * ‖x‖ := by ring

end UniformKIV.BGC

namespace UniformKIV.BGC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

lemma int_sq_bdd (ρ : Measure H) [IsProbabilityMeasure ρ] {a : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
  refine Integrable.of_bound (C := a ^ 2) (continuous_norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma t2_eq (ρ : Measure H) [IsProbabilityMeasure ρ] {a : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (ν : Measure H) (hν : IsGaussianWithCov ν (∫ x, outer x x ∂ρ)) {k : ℕ} (v : Fin k → H)
    (hv : Orthonormal ℝ v) :
    ∫ z, ‖z - ∑ j, ⟪v j, z⟫_ℝ • v j‖ ^ 2 ∂ν = ∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ := by
  have hint2 := int_sq_bdd ρ ha
  have hfc : Continuous (res v) := res_cont v
  have hf2 : Integrable (fun x => ‖res v x‖ ^ 2) ρ := by
    refine Integrable.of_bound (C := ((1 + k) * a) ^ 2)
      ((continuous_norm.pow 2).comp hfc).aestronglyMeasurable ?_
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((res_norm_le v hv x).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  haveI := hν.1
  have hν' : IsGaussianWithCov (ν.map (res v)) (∫ x, outer (res v x) (res v x) ∂ρ) := by
    refine ⟨Measure.isProbabilityMeasure_map hfc.measurable.aemeasurable, fun h => ?_⟩
    rw [Measure.map_map (by fun_prop) hfc.measurable]
    have e : ((fun x => ⟪x, h⟫_ℝ) ∘ res v) = fun z => ⟪z, res v h⟫_ℝ := by
      funext z; exact res_symm v z h
    rw [e, hν.2 (res v h)]
    have hq : ⟪res v h, (∫ x, outer x x ∂ρ) (res v h)⟫_ℝ =
        ⟪h, (∫ x, outer (res v x) (res v x) ∂ρ) h⟫_ℝ := by
      rw [quad2_f ρ hfc.aestronglyMeasurable hf2]
      have := quad2_f ρ (f := fun x => x) aestronglyMeasurable_id (by simpa using hint2)
        (res v h) (res v h)
      rw [this]
      congr 1; funext x
      rw [res_symm v h x]
    rw [hq]
  have := gaussian_sq_norm_eq ρ (res v) hfc.aestronglyMeasurable hf2 (ν.map (res v)) hν'
  rw [integral_map (f := fun z : H => ‖z‖ ^ 2) hfc.measurable.aemeasurable
    (by fun_prop)] at this
  exact this

end UniformKIV.BGC

open UniformKIV.BGC in
set_option maxHeartbeats 1600000 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ (n m : ℕ), 2 ≤ n → 1 ≤ m → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      ∀ ν : Measure H, IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∃ κ : ProbabilityTheory.Kernel (Fin n → H) ((Fin n → Fin n → ℝ) × H),
        ProbabilityTheory.IsMarkovKernel κ ∧ (∀ v, (κ v).map Prod.fst = multLaw n) ∧
        (∀ v, (κ v).map Prod.snd = ν) ∧
        (((Measure.pi (fun _ : Fin n => ρ)) ⊗ₘ κ) {q | C * Real.log (2 / η) ^ ((3 : ℝ) / 2) *
            ((m : ℝ) ^ ((1 : ℝ) / 4) *
                (a ^ 2 * localWidthSq (∫ x, outer x x ∂ρ) 0 / n + a ^ 4 / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) +
              localWidth (∫ x, outer x x ∂ρ) m) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.2.1 i j / Real.sqrt 2) • (q.1 i - q.1 j) - q.2.2‖}).toReal ≤
          6 * η := by
  refine ⟨60, by norm_num, ?_⟩
  intro H _ _ _ _ _ _ ρ _ a ha hmean n m hn hm η hη0 hη1 ν hν
  have ha0 : 0 ≤ a := by
    obtain ⟨x, hx⟩ := ha.exists
    exact (norm_nonneg x).trans hx
  have hint2 := int_sq_bdd ρ ha
  have hquad : ∀ h g : H, ⟪h, (∫ x, outer x x ∂ρ) g⟫_ℝ = ∫ x, ⟪h, x⟫_ℝ * ⟪g, x⟫_ℝ ∂ρ := by
    intro h g
    simpa using quad2_f ρ (f := fun x => x) aestronglyMeasurable_id (by simpa using hint2) h g
  have hsym : ∀ x y : H, ⟪(∫ x, outer x x ∂ρ) x, y⟫_ℝ = ⟪x, (∫ x, outer x x ∂ρ) y⟫_ℝ := by
    intro x y
    rw [real_inner_comm, hquad, hquad]
    congr 1; funext z; ring
  have hpos : ∀ x : H, 0 ≤ ⟪x, (∫ x, outer x x ∂ρ) x⟫_ℝ := by
    intro x; rw [hquad]; exact integral_nonneg fun z => mul_self_nonneg _
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  -- the finite-rank projection
  obtain ⟨k, hkm, v, hv, htail⟩ := finite_rank_tail ρ a ha m (if 0 < a then a ^ 2 / n else 1)
    (by split_ifs with h
        · exact div_pos (pow_pos h 2) (by exact_mod_cast (show 0 < n by omega))
        · exact one_pos)
  have ht : ∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ ≤
      localWidth (∫ x, outer x x ∂ρ) m ^ 2 + a ^ 2 / n := by
    by_cases h : 0 < a
    · simpa [h] using htail
    · have ha' : a = 0 := le_antisymm (not_lt.1 h) ha0
      have hz : (fun x => ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2) =ᵐ[ρ] fun _ => 0 := by
        filter_upwards [ha] with x hx
        have : x = 0 := norm_le_zero_iff.1 (ha' ▸ hx)
        simp [this]
      rw [integral_congr_ae hz, integral_zero]
      positivity
  have ht2 := t2_eq ρ ha ν hν v hv
  -- the abstract bound and the covariance estimates
  obtain ⟨κ, hκ, hfst, hsnd, hbd⟩ := bootstrap_abstract_bound (∫ x, outer x x ∂ρ) hsym hpos ν hν
    n k hn1 v hv η hη0 (by linarith)
  obtain ⟨hb1, hb2⟩ := bootstrap_cov_estimation ρ a ha hmean n k hn1 v hv η hη0 (by linarith)
  refine ⟨κ, hκ, hfst, hsnd, ?_⟩
  -- constants
  have hL1 : 1 ≤ Real.log (2 / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have : 4 ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
    linarith
  have hF : 3 + Real.sqrt (2 * Real.log (1 / η)) ≤ 5 * Real.sqrt (Real.log (2 / η)) := by
    have hl : Real.log (1 / η) ≤ Real.log (2 / η) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hη0.le)
    have h1 : Real.sqrt (2 * Real.log (1 / η)) ≤ Real.sqrt 2 * Real.sqrt (Real.log (2 / η)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 : 1 ≤ Real.sqrt (Real.log (2 / η)) := by rw [Real.one_le_sqrt]; exact hL1
    nlinarith
  have hlw0 : 0 ≤ localWidthSq (∫ x, outer x x ∂ρ) 0 := lwSq_nonneg _ hpos 0
  have hσ0 : localWidth (∫ x, outer x x ∂ρ) 0 ^ 2 = localWidthSq (∫ x, outer x x ∂ρ) 0 := by
    rw [localWidth, Real.sq_sqrt hlw0]
  -- the bad data sets
  obtain ⟨D1f, hD1f⟩ : ∃ D1f : (Fin n → H) → ℝ, D1f = fun u => Real.sqrt (∑ i, ∑ j,
      ((n : ℝ)⁻¹ * ∑ l, ⟪v i, u l⟫_ℝ * ⟪v j, u l⟫_ℝ -
        ⟪v i, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ * ⟪v j, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ -
        ⟪v i, (∫ x, outer x x ∂ρ) (v j)⟫_ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Tf, hTf⟩ : ∃ Tf : (Fin n → H) → ℝ,
      Tf = fun u => (n : ℝ)⁻¹ * ∑ l, ‖u l - ∑ j, ⟪v j, u l⟫_ℝ • v j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ := ⟨_, rfl⟩
  obtain ⟨th1, hth1⟩ : ∃ th1 : ℝ, th1 = 3 * a * localWidth (∫ x, outer x x ∂ρ) 0 *
      Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * Real.log (2 / η) / n +
      32 * a ^ 2 * Real.log (2 / η) ^ 2 / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨th2, hth2⟩ : ∃ th2 : ℝ, th2 = t + 3 * a * Real.sqrt (t * Real.log (2 / η) / n) +
      4 * a ^ 2 * Real.log (2 / η) / n := ⟨_, rfl⟩
  have hD1c : Continuous D1f := by rw [hD1f]; fun_prop
  have hTc : Continuous Tf := by rw [hTf]; fun_prop
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set (Fin n → H), Bad = {u | th1 < D1f u} ∪ {u | th2 < Tf u} :=
    ⟨_, rfl⟩
  have hBadm : MeasurableSet Bad := by
    rw [hBad]
    exact (measurableSet_lt measurable_const hD1c.measurable).union
      (measurableSet_lt measurable_const hTc.measurable)
  have hpiBad : ((Measure.pi fun _ : Fin n => ρ) Bad).toReal ≤ 3 * η := by
    have e1 : {u | th1 < D1f u} = {u : Fin n → H | 3 * a * localWidth (∫ x, outer x x ∂ρ) 0 *
          Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * Real.log (2 / η) / n +
          32 * a ^ 2 * Real.log (2 / η) ^ 2 / (n : ℝ) ^ 2 <
        Real.sqrt (∑ i, ∑ j, ((n : ℝ)⁻¹ * ∑ l, ⟪v i, u l⟫_ℝ * ⟪v j, u l⟫_ℝ -
          ⟪v i, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ * ⟪v j, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ -
          ⟪v i, (∫ x, outer x x ∂ρ) (v j)⟫_ℝ) ^ 2)} := by rw [hth1, hD1f]
    have e2 : {u | th2 < Tf u} = {u : Fin n → H |
        (∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) +
          3 * a * Real.sqrt ((∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) * Real.log (2 / η) / n) +
          4 * a ^ 2 * Real.log (2 / η) / n <
        (n : ℝ)⁻¹ * ∑ l, ‖u l - ∑ j, ⟪v j, u l⟫_ℝ • v j‖ ^ 2} := by rw [hth2, hTf, htdef]
    rw [hBad]
    calc ((Measure.pi fun _ : Fin n => ρ) ({u | th1 < D1f u} ∪ {u | th2 < Tf u})).toReal
        ≤ ((Measure.pi fun _ : Fin n => ρ) {u | th1 < D1f u}).toReal +
          ((Measure.pi fun _ : Fin n => ρ) {u | th2 < Tf u}).toReal :=
          measureReal_union_le _ _
      _ ≤ 2 * η + η := by rw [e1, e2]; exact add_le_add hb1 hb2
      _ = 3 * η := by ring
  -- the threshold comparison on good data
  obtain ⟨THR, hTHR⟩ : ∃ THR : ℝ, THR = 60 * Real.log (2 / η) ^ ((3 : ℝ) / 2) *
      ((m : ℝ) ^ ((1 : ℝ) / 4) *
        (a ^ 2 * localWidthSq (∫ x, outer x x ∂ρ) 0 / n + a ^ 4 / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) +
        localWidth (∫ x, outer x x ∂ρ) m) := ⟨_, rfl⟩
  have hgood : ∀ u, u ∉ Bad → (3 + Real.sqrt (2 * Real.log (1 / η))) *
      ((k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (D1f u) + Real.sqrt (Tf u) + Real.sqrt t) ≤ THR := by
    intro u hu
    rw [hBad] at hu
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hu
    have ht0 : 0 ≤ t := by rw [htdef]; exact integral_nonneg fun x => by positivity
    have hTf0 : 0 ≤ Tf u := by rw [hTf]; positivity
    have hD0 : 0 ≤ D1f u := by rw [hD1f]; exact Real.sqrt_nonneg _
    have := alg (Real.log (2 / η)) a (localWidth (∫ x, outer x x ∂ρ) 0)
      (localWidth (∫ x, outer x x ∂ρ) m) n m k (D1f u) (Tf u) t
      (3 + Real.sqrt (2 * Real.log (1 / η))) hL1 ha0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hnR (Nat.cast_nonneg k) (by exact_mod_cast hkm) (by exact_mod_cast hm)
      (hu.1.trans (le_of_eq hth1)) hTf0 ht0 hD0 (hu.2.trans (le_of_eq hth2))
      (htdef ▸ ht) (by positivity) hF
    rw [hσ0] at this
    rw [hTHR]; exact this
  -- the measure of the event
  obtain ⟨S, hS⟩ : ∃ S : Set ((Fin n → H) × ((Fin n → Fin n → ℝ) × H)),
      S = {q | THR < ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.2.1 i j / Real.sqrt 2) • (q.1 i - q.1 j) - q.2.2‖} :=
    ⟨_, rfl⟩
  have hGc : Continuous fun q : (Fin n → H) × ((Fin n → Fin n → ℝ) × H) =>
      (n : ℝ)⁻¹ • ∑ i, ∑ j, (q.2.1 i j / Real.sqrt 2) • (q.1 i - q.1 j) := by fun_prop
  have hSm : MeasurableSet S := hS ▸
    measurableSet_lt measurable_const ((hGc.sub continuous_snd.snd).norm.measurable)
  have hpt : ∀ u, κ u (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal (3 * η) + Bad.indicator 1 u := by
    intro u
    by_cases hu : u ∈ Bad
    · rw [Set.indicator_of_mem hu]
      exact (prob_le_one).trans (le_add_self)
    · rw [Set.indicator_of_notMem hu, add_zero]
      have hsub : Prod.mk u ⁻¹' S ⊆ {q | (3 + Real.sqrt (2 * Real.log (1 / η))) *
            ((k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt (∑ a, ∑ b,
                ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
                  ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ -
                  ⟪v a, (∫ x, outer x x ∂ρ) (v b)⟫_ℝ) ^ 2)) +
              Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) +
              Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν)) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖} := by
        intro q hq
        rw [hS] at hq
        simp only [Set.mem_preimage, Set.mem_setOf_eq] at hq ⊢
        refine lt_of_le_of_lt ?_ hq
        have := hgood u hu
        rw [hD1f, hTf, htdef] at this
        simp only at this
        rw [ht2]; exact this
      calc κ u (Prod.mk u ⁻¹' S) ≤ κ u {q | (3 + Real.sqrt (2 * Real.log (1 / η))) *
            ((k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt (∑ a, ∑ b,
                ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
                  ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ -
                  ⟪v a, (∫ x, outer x x ∂ρ) (v b)⟫_ℝ) ^ 2)) +
              Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) +
              Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν)) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖} := measure_mono hsub
        _ = ENNReal.ofReal (κ u {q | (3 + Real.sqrt (2 * Real.log (1 / η))) *
            ((k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt (∑ a, ∑ b,
                ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
                  ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ -
                  ⟪v a, (∫ x, outer x x ∂ρ) (v b)⟫_ℝ) ^ 2)) +
              Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) +
              Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν)) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (3 * η) := ENNReal.ofReal_le_ofReal (hbd u)
  have hfin : ∫⁻ u, κ u (Prod.mk u ⁻¹' S) ∂(Measure.pi fun _ : Fin n => ρ) ≤
      ENNReal.ofReal (3 * η) + (Measure.pi fun _ : Fin n => ρ) Bad := by
    calc ∫⁻ u, κ u (Prod.mk u ⁻¹' S) ∂(Measure.pi fun _ : Fin n => ρ)
        ≤ ∫⁻ u, ENNReal.ofReal (3 * η) + Bad.indicator 1 u ∂(Measure.pi fun _ : Fin n => ρ) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (3 * η) + (Measure.pi fun _ : Fin n => ρ) Bad := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one hBadm]
  have hS' : {q : (Fin n → H) × ((Fin n → Fin n → ℝ) × H) | 60 * Real.log (2 / η) ^ ((3 : ℝ) / 2) *
            ((m : ℝ) ^ ((1 : ℝ) / 4) *
                (a ^ 2 * localWidthSq (∫ x, outer x x ∂ρ) 0 / n + a ^ 4 / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) +
              localWidth (∫ x, outer x x ∂ρ) m) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.2.1 i j / Real.sqrt 2) • (q.1 i - q.1 j) - q.2.2‖} = S := by
    rw [hS, hTHR]
  rw [hS', Measure.compProd_apply hSm]
  have hne : ENNReal.ofReal (3 * η) + (Measure.pi fun _ : Fin n => ρ) Bad ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩
  calc (∫⁻ u, κ u (Prod.mk u ⁻¹' S) ∂(Measure.pi fun _ : Fin n => ρ)).toReal
      ≤ (ENNReal.ofReal (3 * η) + (Measure.pi fun _ : Fin n => ρ) Bad).toReal :=
        ENNReal.toReal_mono hne hfin
    _ = 3 * η + ((Measure.pi fun _ : Fin n => ρ) Bad).toReal := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
          ENNReal.toReal_ofReal (by positivity)]
    _ ≤ 6 * η := by linarith
