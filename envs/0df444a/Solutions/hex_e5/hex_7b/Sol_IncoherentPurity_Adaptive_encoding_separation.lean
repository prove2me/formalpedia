-- Prove2me | solution 1 for IncoherentPurity.Adaptive.encoding_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:30:10.516083+00:00
-- url     : https://prove2.me/submissions/0ce9f122-6f0d-47df-8c8e-4df7f90b34a7

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive
open scoped NNReal

lemma aux_es_moments (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = v ∧ (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v:ℝ) ^ 2 := by
  set f : ℝ → ℝ := fun t => Real.exp (0 * t + (v:ℝ) * t ^ 2 / 2) with hf
  have hd : ∀ t, HasDerivAt (fun t => 0 * t + (v:ℝ) * t ^ 2 / 2) ((v:ℝ) * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 0 * t + (v:ℝ) * t ^ 2 / 2)
        (0 * 1 + (v:ℝ) * (↑2 * t ^ (2 - 1)) / 2) t :=
      ((hasDerivAt_id t).const_mul 0).add (((hasDerivAt_pow 2 t).const_mul (v:ℝ)).div_const 2)
    convert h1 using 1; simp; ring
  have hf' : ∀ t, HasDerivAt f ((v:ℝ) * t * f t) t := by
    intro t
    convert (hd t).exp using 1
    simp [hf]; ring
  have d1 : deriv f = fun t => (v:ℝ) * t * f t := funext fun t => (hf' t).deriv
  have d2 : deriv (fun t => (v:ℝ) * t * f t) = fun t => ((v:ℝ) + (v:ℝ)^2 * t^2) * f t := by
    funext t
    have h : HasDerivAt (fun t => (v:ℝ) * t * f t) ((v:ℝ) * 1 * f t + (v:ℝ) * t * ((v:ℝ) * t * f t)) t :=
      ((hasDerivAt_id t).const_mul (v:ℝ)).mul (hf' t)
    rw [h.deriv]; ring
  have d3 : deriv (fun t => ((v:ℝ) + (v:ℝ)^2 * t^2) * f t)
      = fun t => (3 * (v:ℝ)^2 * t + (v:ℝ)^3 * t^3) * f t := by
    funext t
    have h : HasDerivAt (fun t => ((v:ℝ) + (v:ℝ)^2 * t^2) * f t)
        ((v:ℝ)^2 * (↑2 * t ^ (2-1)) * f t + ((v:ℝ) + (v:ℝ)^2 * t^2) * ((v:ℝ) * t * f t)) t :=
      (((hasDerivAt_pow 2 t).const_mul ((v:ℝ)^2)).const_add (v:ℝ)).mul (hf' t)
    rw [h.deriv]; simp; ring
  have d4 : deriv (fun t => (3 * (v:ℝ)^2 * t + (v:ℝ)^3 * t^3) * f t) 0 = 3 * (v:ℝ)^2 := by
    have h : HasDerivAt (fun t => (3 * (v:ℝ)^2 * t + (v:ℝ)^3 * t^3) * f t)
      ((3 * (v:ℝ)^2 * 1 + (v:ℝ)^3 * (↑3 * 0 ^ (3-1))) * f 0 +
        (3 * (v:ℝ)^2 * 0 + (v:ℝ)^3 * 0^3) * ((v:ℝ) * 0 * f 0)) 0 :=
      ((((hasDerivAt_id (0:ℝ)).const_mul (3 * (v:ℝ)^2)).add
      ((hasDerivAt_pow 3 (0:ℝ)).const_mul ((v:ℝ)^3))).mul (hf' 0))
    rw [h.deriv]; simp [hf]
  have hm : mgf (fun x => x) (gaussianReal 0 v) = f := by
    rw [mgf_fun_id_gaussianReal]
  have h0 : (0:ℝ) ∈ interior (integrableExpSet (fun x => x) (gaussianReal 0 v)) := by simp
  constructor
  · have := iteratedDeriv_mgf_zero h0 2
    rw [hm] at this
    simp only [Pi.pow_apply] at this
    rw [← this]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [d1, d2]; simp [hf]
  · have := iteratedDeriv_mgf_zero h0 4
    rw [hm] at this
    simp only [Pi.pow_apply] at this
    rw [← this]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [d1, d2, d3, d4]

lemma aux_es_memLp (v : ℝ≥0) : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 v) := by
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 v) := memLp_id_gaussianReal 4
  have : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 := ⟨by
    rw [← two_mul, show (4:ℝ≥0∞) = 2*2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  have := h4.mul (r := 2) h4
  convert this using 1
  funext x; simp [sq]

lemma aux_es_var (v : ℝ≥0) : Var[fun x : ℝ => x ^ 2; gaussianReal 0 v] = 2 * (v:ℝ) ^ 2 := by
  rw [variance_eq_sub (aux_es_memLp v)]
  obtain ⟨h2, h4⟩ := aux_es_moments v
  simp only [Pi.pow_apply]
  rw [h2]
  have : ∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 v = ∫ x, x ^ 4 ∂gaussianReal 0 v := by
    congr 1; funext x; ring
  rw [this, h4]; ring

lemma aux_es_cheb (D : ℕ) (w : ℝ≥0) (t : ℝ) (ht : 0 < t) :
    (Measure.pi fun _ : Fin D => gaussianReal 0 w) {θ | t ≤ |∑ i, θ i ^ 2 - D * (w:ℝ)|}
      ≤ ENNReal.ofReal (2 * D * (w:ℝ) ^ 2 / t ^ 2) := by
  set μ := Measure.pi fun _ : Fin D => gaussianReal 0 w
  have hX : (fun θ : Fin D → ℝ => ∑ i, θ i ^ 2) = ∑ i, fun θ : Fin D → ℝ => (fun x : ℝ => x ^ 2) (θ i) := by
    funext θ; simp [Finset.sum_apply]
  have hvar : Var[fun θ : Fin D → ℝ => ∑ i, θ i ^ 2; μ] = 2 * D * (w:ℝ) ^ 2 := by
    rw [hX, variance_sum_pi (fun _ => aux_es_memLp w)]
    simp [aux_es_var]; ring
  have hmean : μ[fun θ : Fin D → ℝ => ∑ i, θ i ^ 2] = D * (w:ℝ) := by
    rw [integral_finsetSum]
    · simp only [μ]
      rw [Finset.sum_congr rfl (fun i _ => integral_comp_eval (μ := fun _ : Fin D => gaussianReal 0 w)
        (i := i) (f := fun x : ℝ => x ^ 2) (by fun_prop))]
      simp [(aux_es_moments w).1]
    · intro i _
      exact ((aux_es_memLp w).comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two
  have hmem : MemLp (fun θ : Fin D → ℝ => ∑ i, θ i ^ 2) 2 μ := by
    rw [hX]
    exact memLp_finsetSum' _ (fun i _ => (aux_es_memLp w).comp_measurePreserving (measurePreserving_eval _ i))
  have := meas_ge_le_variance_div_sq hmem ht
  rw [hvar, hmean] at this
  exact this


lemma aux_es_purity {d : ℕ} (hd : 0 < d) (E : Encoding d) (θ : Vec (gaussDim d)) :
    powerSum (encoded E θ) 2 = 1 / (d:ℝ) + ∑ i, θ i ^ 2 := by
  have htrP : (perturbation E θ).trace = 0 := by
    simp [perturbation, trace_sum, trace_smul, E.traceless]
  have hPP : ((perturbation E θ) * (perturbation E θ)).trace.re = ∑ i, θ i ^ 2 := by
    simp only [perturbation, Finset.sum_mul_sum, smul_mul_smul, trace_sum, trace_smul,
      Complex.re_sum, Complex.smul_re, E.orthonormal]
    simp [sq]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold powerSum encoded
  set P := perturbation E θ
  have : ((1 / (d:ℝ)) • (1 : Op d) + P) ^ 2
      = ((1 / (d:ℝ))^2) • (1 : Op d) + (2 / (d:ℝ)) • P + P * P := by
    rw [sq, add_mul, mul_add, mul_add, smul_mul_smul, one_mul, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]
    rw [show (2 / (d:ℝ)) • P = (1/(d:ℝ)) • P + (1/(d:ℝ)) • P by rw [← add_smul]; ring_nf]
    abel_nf; simp [sq]; abel
  rw [this, trace_add, trace_add, trace_smul, trace_smul, htrP, trace_one]
  simp only [Complex.add_re, Complex.smul_re, hPP]
  simp
  field_simp

lemma aux_es_sep (k y ε c₀ P₀ P₁ : ℝ) (hk : 0 < k) (hy : y ≤ c₀ * k)
    (hc : c₀ ≤ 1/20) (hε : 0 < ε) (hε1 : ε ≤ 1/2000) (hP₀ : P₀ ≤ k + y + ε * k)
    (hP₁ : k + y + 9 * ε * k ≤ P₁) : (1+ε) * P₀ < (1-ε) * P₁ := by
  have hc' : c₀ * k ≤ k / 20 := by nlinarith
  have hek : ε * k ≤ k / 2000 := by nlinarith
  have hpos : 0 < ε * (6 * k - 2 * y - 10 * (ε * k)) := mul_pos hε (by linarith)
  have hid : (1-ε) * (k + y + 9 * ε * k) - (1+ε) * (k + y + ε * k)
      = ε * (6 * k - 2 * y - 10 * (ε * k)) := by ring
  calc (1+ε) * P₀ ≤ (1+ε) * (k + y + ε * k) := by gcongr
    _ < (1-ε) * (k + y + 9 * ε * k) := by linarith
    _ ≤ (1-ε) * P₁ := by gcongr; linarith

theorem solution : ∃ cstar : ℝ, 0 < cstar ∧ cstar < 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ cstar →
  ∃ (d₀ : ℕ) (ε₀ : ℝ), 1 < d₀ ∧ 0 < ε₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  priorAlpha c₀ d ε < 1/4 ∧ ∀ E : Encoding d, 
    (∀ i : Fin 2, (gaussianPrior (gaussDim d) (priorV c₀ d ε i))
      (goodPuritySet E c₀ ε i)ᶜ ≤ ENNReal.ofReal (1/100 : ℝ)) ∧
    ∀ (θ₀ θ₁ : Vec (gaussDim d)), θ₀ ∈ goodPuritySet E c₀ ε 0 →
      θ₁ ∈ goodPuritySet E c₀ ε 1 →
      (1+ε)*powerSum (encoded E θ₀) 2 < (1-ε)*powerSum (encoded E θ₁) 2 := by
  refine ⟨1/20, by norm_num, by norm_num, fun c₀ hc₀ hc₀s => ?_⟩
  refine ⟨⌈100 / c₀⌉₊ + 2, c₀ / 100, by omega, by positivity, fun d hd ε hε hεs => ?_⟩
  -- basic facts
  have hdpos : 0 < d := by omega
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hdR : (0:ℝ) < d := by linarith
  have hcd : 100 < c₀ * d := by
    have h1 : 100 / c₀ ≤ (⌈100 / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈100 / c₀⌉₊ + 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h2
    have h3 : 100 / c₀ < d := by linarith
    rwa [div_lt_iff₀ hc₀, mul_comm] at h3
  have hDcast : (gaussDim d : ℝ) = (d:ℝ)^2 - 1 := by
    unfold gaussDim
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hdpos)]; push_cast; ring
  set D : ℝ := (gaussDim d : ℝ) with hDdef
  have hDlo : 3 * (d:ℝ)^2 / 4 ≤ D := by rw [hDcast]; nlinarith
  have hDhi : D ≤ (d:ℝ)^2 := by rw [hDcast]; linarith
  have hDpos : 0 < D := by nlinarith
  set m : ℝ := min 1 ((d:ℝ) * ε) with hmdef
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ (d:ℝ) * ε := min_le_right _ _
  set v₀ := priorV0 c₀ d ε with hv₀def
  have hv0 : v₀ = c₀ * m / (d:ℝ)^3 := rfl
  have hv0pos : 0 < v₀ := by rw [hv0]; positivity
  have hv0le : v₀ ≤ c₀ * ε / (d:ℝ)^2 := by
    rw [hv0, div_le_div_iff₀ (by positivity) (by positivity)]
    have : c₀ * m * (d:ℝ)^2 ≤ c₀ * ((d:ℝ) * ε) * (d:ℝ)^2 := by gcongr
    nlinarith
  have hDv0 : D * v₀ ≤ c₀ / d := by
    rw [hv0]
    have : D * (c₀ * m / (d:ℝ)^3) ≤ (d:ℝ)^2 * (c₀ * 1 / (d:ℝ)^3) := by gcongr
    calc D * (c₀ * m / (d:ℝ)^3) ≤ (d:ℝ)^2 * (c₀ * 1 / (d:ℝ)^3) := this
      _ = c₀ / d := by field_simp
  set α := priorAlpha c₀ d ε with hαdef
  have hα : α = 10 * ε / (D * d * v₀) := rfl
  have hαpos : 0 < α := by rw [hα]; positivity
  have hDα : D * ((1 + α) * v₀) = D * v₀ + 10 * ε / d := by
    rw [hα]; field_simp
  have hα4 : α < 1/4 := by
    rw [hα, div_lt_iff₀ (by positivity), hv0]
    have key : 40 * ε * (d:ℝ)^2 < D * c₀ * m := by
      rcases min_cases 1 ((d:ℝ) * ε) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hmdef, h1]
        have : 40 * ε ≤ 40 * (c₀/100) := by linarith
        nlinarith [sq_nonneg (d:ℝ)]
      · rw [hmdef, h1]
        have h5 : 40 * (d:ℝ) < D * c₀ := by nlinarith
        nlinarith [mul_lt_mul_of_pos_right h5 (show 0 < (d:ℝ) * ε by positivity)]
    have : 1/4 * (D * d * (c₀ * m / (d:ℝ)^3)) = D * c₀ * m / (4 * (d:ℝ)^2) := by
      field_simp
    rw [this, lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨hα4, fun E => ⟨fun i => ?_, fun θ₀ θ₁ h₀ h₁ => ?_⟩⟩
  · -- probability bound
    set w := priorV c₀ d ε i with hw
    have hwnn : 0 ≤ w := by
      rw [hw]; unfold priorV; split_ifs
      · exact hv0pos.le
      · exact mul_nonneg (by linarith) hv0pos.le
    have hwle : w ≤ 5/4 * v₀ := by
      rw [hw]; unfold priorV; split_ifs
      · linarith
      · change (1 + α) * v₀ ≤ _; nlinarith
    have hsub : (goodPuritySet E c₀ ε i)ᶜ ⊆
        {θ : Fin (gaussDim d) → ℝ | ε / d ≤ |∑ j, θ j ^ 2 - (gaussDim d : ℕ) * ((Real.toNNReal w : NNReal) : ℝ)|} := by
      intro θ hθ
      simp only [goodPuritySet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hθ ⊢
      rw [aux_es_purity hdpos, purityCenter] at hθ
      rw [Real.coe_toNNReal _ hwnn]
      calc ε / d ≤ _ := hθ.le
        _ = _ := by congr 1; rw [hw]; ring
    refine (measure_mono hsub).trans ((aux_es_cheb _ _ _ (by positivity)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [Real.coe_toNNReal _ hwnn, div_le_iff₀ (by positivity)]
    have hw2 : w ≤ 5/4 * (c₀ * ε / (d:ℝ)^2) := by linarith
    have hw3 : w^2 ≤ (5/4 * (c₀ * ε / (d:ℝ)^2))^2 := by gcongr
    have hc2 : c₀^2 ≤ 1/400 := by nlinarith
    calc 2 * ((gaussDim d : ℕ) : ℝ) * w^2 ≤ 2 * (d:ℝ)^2 * (5/4 * (c₀ * ε / (d:ℝ)^2))^2 := by
          gcongr
      _ = 25/8 * c₀^2 * (ε / d)^2 := by field_simp; ring
      _ ≤ 25/8 * (1/400) * (ε / d)^2 := by gcongr
      _ ≤ 1/100 * (ε / d)^2 := by nlinarith [sq_nonneg (ε / d)]
  · -- separation
    have hp0 : priorV c₀ d ε 0 = v₀ := by rw [priorV, if_pos rfl]
    have hp1 : priorV c₀ d ε 1 = (1 + α) * v₀ := by rw [priorV, if_neg (by decide)]
    replace h₀ : |powerSum (encoded E θ₀) 2 - purityCenter c₀ d ε 0| ≤ ε / d := h₀
    replace h₁ : |powerSum (encoded E θ₁) 2 - purityCenter c₀ d ε 1| ≤ ε / d := h₁
    rw [purityCenter, hp0] at h₀
    rw [purityCenter, hp1, ← hDdef, hDα] at h₁
    rw [← hDdef] at h₀
    generalize powerSum (encoded E θ₀) 2 = P₀ at h₀ ⊢
    generalize powerSum (encoded E θ₁) 2 = P₁ at h₁ ⊢
    clear_value D m v₀ α
    have hP₀ : P₀ ≤ 1/(d:ℝ) + D * v₀ + ε/d := by linarith only [(abs_le.mp h₀).2]
    have hP₁ : 1/(d:ℝ) + D * v₀ + 9 * ε/d ≤ P₁ := by
      have h1 := (abs_le.mp h₁).1
      have h2 : 10 * ε / d - ε / d = 9 * ε / d := by ring
      linarith only [h1, h2]
    have hε1 : ε ≤ 1/2000 := by linarith only [hεs, hc₀s]
    refine aux_es_sep (1/(d:ℝ)) (D * v₀) ε c₀ P₀ P₁ (by positivity)
      ?_ hc₀s hε hε1 ?_ ?_
    · calc D * v₀ ≤ c₀ / d := hDv0
        _ = c₀ * (1 / d) := by ring
    · calc P₀ ≤ 1/(d:ℝ) + D * v₀ + ε/d := hP₀
        _ = _ := by ring
    · calc 1/(d:ℝ) + D * v₀ + 9 * ε * (1/d) = 1/(d:ℝ) + D * v₀ + 9 * ε/d := by ring
        _ ≤ P₁ := hP₁
