-- Prove2me | solution 1 for ShapeSOS.ConvexConsistency.quadratic_minimizers
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:53:25.262316+00:00
-- url     : https://prove2.me/submissions/0e2de7f0-ad2a-4339-b686-9559456bf0c5

import Definitions.hex_67.hex_e1.Def_ShapeSOS_ConvexConsistency_Geometry

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory
open ShapeSOS.ConvexConsistency

noncomputable def qQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Vec n) : ℝ :=
  ∑ i, ∑ j, v i * A i j * v j

lemma quad_mid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) (c : ℝ) (x y : Vec n) :
    quadratic A b c x + quadratic A b c y - 2 * quadratic A b c ((1/2 : ℝ) • x + (1/2 : ℝ) • y)
      = qQ A (x - y) / 2 := by
  have hm : ∑ i, ∑ j, ((1/2 : ℝ) • x + (1/2 : ℝ) • y) i * A i j * ((1/2 : ℝ) • x + (1/2 : ℝ) • y) j
      = 1/4 * (∑ i, ∑ j, x i * A i j * x j) + 1/4 * (∑ i, ∑ j, x i * A i j * y j)
        + 1/4 * (∑ i, ∑ j, y i * A i j * x j) + 1/4 * (∑ i, ∑ j, y i * A i j * y j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hd : qQ A (x - y)
      = (∑ i, ∑ j, x i * A i j * x j) - (∑ i, ∑ j, x i * A i j * y j)
        - (∑ i, ∑ j, y i * A i j * x j) + (∑ i, ∑ j, y i * A i j * y j) := by
    simp only [qQ, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hl : ∑ i, b i * ((1/2 : ℝ) • x + (1/2 : ℝ) • y) i
      = 1/2 * (∑ i, b i * x i) + 1/2 * (∑ i, b i * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp only [quadratic]
  rw [hm, hd, hl]
  ring

lemma qQ_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (v : Vec n) :
    qQ A (s • v) = s ^ 2 * qQ A v := by
  simp only [qQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma qQ_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : qQ A 0 = 0 := by
  simp [qQ]

theorem solution (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Vec n) (c : ℝ) (hstrict : StrictConvexOn ℝ Set.univ (quadratic A b c))
    (S : Set (Vec n)) (hclosed : IsClosed S) (hconvex : Convex ℝ S)
    (xstar : Vec n) (hmin : Minimizes S (quadratic A b c) xstar)
    (x : ℕ → Vec n) (hx : ∀ j, x j ∈ S)
    (hvalues : Tendsto (fun j => quadratic A b c (x j)) atTop (𝓝 (quadratic A b c xstar))) :
    Tendsto (fun j => norm₂ (x j - xstar)) atTop (𝓝 0) := by
  set q := quadratic A b c with hq
  have hpos : ∀ v : Vec n, v ≠ 0 → 0 < qQ A v := by
    intro v hv
    have h := hstrict.2 (Set.mem_univ v) (Set.mem_univ 0) hv (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    have hm := quad_mid A b c v 0
    rw [sub_zero] at hm
    simp only [smul_eq_mul] at h
    linarith
  have hcont : Continuous (qQ A) := by
    unfold qQ; fun_prop
  obtain ⟨l, hl, hlb⟩ : ∃ l : ℝ, 0 < l ∧ ∀ v : Vec n, l * ‖v‖ ^ 2 ≤ qQ A v := by
    rcases (Metric.sphere (0 : Vec n) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun v => ?_⟩
      have : v = 0 := by
        by_contra hv
        have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec n) 1 := by
          simp [norm_smul, norm_ne_zero_iff.mpr hv]
        rw [he] at hmem; exact hmem
      subst this; simp [qQ_zero]
    · obtain ⟨w0, hw0, hmin0⟩ := (isCompact_sphere (0 : Vec n) 1).exists_isMinOn hne
        hcont.continuousOn
      have hw0ne : w0 ≠ 0 := by
        intro h; subst h; simp at hw0
      refine ⟨qQ A w0, hpos w0 hw0ne, fun v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp [qQ_zero]
      · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec n) 1 := by
          simp [norm_smul, hn]
        have h1 := hmin0 hmem
        simp only [Set.mem_setOf_eq] at h1
        have h2 : v = ‖v‖ • (‖v‖⁻¹ • v) := by
          rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
        calc qQ A w0 * ‖v‖ ^ 2 ≤ qQ A (‖v‖⁻¹ • v) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = qQ A v := by
              have h3 : qQ A v = ‖v‖ ^ 2 * qQ A (‖v‖⁻¹ • v) := by
                rw [← qQ_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
              rw [h3]; ring
  have hbound : ∀ j, l * ‖x j - xstar‖ ^ 2 / 2 ≤ q (x j) - q xstar := by
    intro j
    have hmS : (1/2 : ℝ) • x j + (1/2 : ℝ) • xstar ∈ S :=
      hconvex (hx j) hmin.1 (by norm_num) (by norm_num) (by norm_num)
    have h1 := hmin.2 _ hmS
    have h2 := quad_mid A b c (x j) xstar
    have h3 := hlb (x j - xstar)
    linarith
  have hsq : Tendsto (fun j => ‖x j - xstar‖ ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j => 2 / l * (q (x j) - q xstar)) atTop (𝓝 0) := by
      have := (hvalues.sub_const (q xstar)).const_mul (2 / l)
      simpa using this
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) hlim
    have := hbound j
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith
  have hnorm : Tendsto (fun j => ‖x j - xstar‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at this
    refine this.congr (fun j => ?_)
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hv : Tendsto (fun j => x j - xstar) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hc : Continuous (fun v : Vec n => norm₂ v) := by
    unfold norm₂; fun_prop
  have := (hc.tendsto 0).comp hv
  have h0 : norm₂ (0 : Vec n) = 0 := by simp [norm₂]
  rw [h0] at this
  exact this
