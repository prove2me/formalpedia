-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.res_witness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:51:29.816329+00:00
-- url     : https://prove2.me/submissions/4bd922d1-25ee-49e1-a799-d4fc2688ed84

import Definitions.hex_7c.hex_7c.Def_IdentityTesting39_ExactRadius_Reservoir

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ResW
open IdentityTesting39.ExactRadius

lemma integrable_cont {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h01 : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (h01.mono fun u hu => hC u hu)

lemma sm_lin {q r w e d : ℝ} (h : ScalarMoments q r w e d) (α β γ δ η : ℝ)
    (hpt : ∀ u ∈ Icc (0:ℝ) 1,
      0 ≤ α + β*u + γ*(u-q)^2 + δ*max (u-q) 0 + η*max (q-u) 0) :
    0 ≤ α + β*r + γ*w + δ*e + η*d := by
  obtain ⟨μ, hμ, h01, hr, hw, he, hd⟩ := h
  have i1 : Integrable (fun u : ℝ => u) μ := integrable_cont h01 continuous_id
  have i2 : Integrable (fun u : ℝ => (u-q)^2) μ := integrable_cont h01 (by fun_prop)
  have i3 : Integrable (fun u : ℝ => max (u-q) 0) μ := integrable_cont h01 (by fun_prop)
  have i4 : Integrable (fun u : ℝ => max (q-u) 0) μ := integrable_cont h01 (by fun_prop)
  have hint : ∫ u, (α + β*u + γ*(u-q)^2 + δ*max (u-q) 0 + η*max (q-u) 0) ∂μ =
      α + β*r + γ*w + δ*e + η*d := by
    rw [integral_add, integral_add, integral_add, integral_add, integral_const,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    · simp [hr, hw, he, hd]
    all_goals first
      | exact integrable_const _
      | exact i1.const_mul _ | exact i2.const_mul _ | exact i3.const_mul _ | exact i4.const_mul _
      | exact ((integrable_const _).add (i1.const_mul _))
      | exact (((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _))
      | exact ((((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _)).add
          (i3.const_mul _))
  rw [← hint]
  exact integral_nonneg_of_ae (h01.mono fun u hu => hpt u hu)

lemma sm_dirac (q u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    ScalarMoments q u ((u-q)^2) (max (u-q) 0) (max (q-u) 0) := by
  refine ⟨Measure.dirac u, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ae_dirac_iff (measurableSet_Icc)).mpr hu
  all_goals simp

lemma sm_mix {q r₁ w₁ e₁ d₁ r₂ w₂ e₂ d₂ t : ℝ} (h₁ : ScalarMoments q r₁ w₁ e₁ d₁)
    (h₂ : ScalarMoments q r₂ w₂ e₂ d₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ScalarMoments q (t*r₁ + (1-t)*r₂) (t*w₁ + (1-t)*w₂) (t*e₁ + (1-t)*e₂) (t*d₁ + (1-t)*d₂) := by
  obtain ⟨μ₁, hμ₁, h01₁, hr₁, hw₁, he₁, hd₁⟩ := h₁
  obtain ⟨μ₂, hμ₂, h01₂, hr₂, hw₂, he₂, hd₂⟩ := h₂
  have ht1' : 0 ≤ 1 - t := by linarith
  refine ⟨ENNReal.ofReal t • μ₁ + ENNReal.ofReal (1-t) • μ₂, ⟨?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht0 ht1']; simp
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure h01₁ _, Measure.ae_smul_measure h01₂ _⟩
  all_goals
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal ht1']
    · simp [hr₁, hw₁, he₁, hd₁, hr₂, hw₂, he₂, hd₂]
    · exact (integrable_cont h01₁ (by fun_prop)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_cont h01₂ (by fun_prop)).smul_measure ENNReal.ofReal_ne_top

end ResW
namespace ResW
open IdentityTesting39.ExactRadius

lemma sm_facts {q r w e d : ℝ} (h : ScalarMoments q r w e d) :
    d = q - r + e ∧ 0 ≤ e ∧ 0 ≤ d ∧ 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ w ∧
    (∀ l : ℝ, 2*l*(d+e) - l^2 ≤ w) := by
  have h1 := sm_lin h (-q) 1 0 (-1) 1 (fun u _ => by
    rcases le_total u q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith)
  have h2 := sm_lin h q (-1) 0 1 (-1) (fun u _ => by
    rcases le_total u q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith)
  have h3 := sm_lin h 0 0 0 1 0 (fun u _ => by simp)
  have h4 := sm_lin h 0 0 0 0 1 (fun u _ => by simp)
  have h5 := sm_lin h 0 1 0 0 0 (fun u hu => by simp [hu.1])
  have h6 := sm_lin h 1 (-1) 0 0 0 (fun u hu => by linarith [hu.2])
  have h7 := sm_lin h 0 0 1 0 0 (fun u _ => by nlinarith [sq_nonneg (u-q)])
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro l
  have h8 := sm_lin h (l^2) 0 1 (-2*l) (-2*l) (fun u _ => by
    rcases le_total u q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith [sq_nonneg (q-u-l)]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith [sq_nonneg (u-q-l)])
  linarith

lemma sm_dsq {q r w e d : ℝ} (h : ScalarMoments q r w e d) : d^2 ≤ w := by
  obtain ⟨-, he, hd, -, -, -, hl⟩ := sm_facts h
  have := hl d; nlinarith

lemma sm_exc {q r w e d : ℝ} (h : ScalarMoments q r w e d) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    e ≤ (1-q)*r := by
  have := sm_lin h 0 (1-q) 0 (-1) 0 (fun u hu => by
    rcases le_total u q with h | h
    · rw [max_eq_right (by linarith)]; nlinarith [hu.1]
    · rw [max_eq_left (by linarith)]; nlinarith [hu.2])
  linarith

lemma sm_sparse {q r w e d : ℝ} (h : ScalarMoments q r w e d) (hq : 0 < q) (m : ℝ)
    (hm : q^2 ≤ m^2) :
    2*q*d + 2*m*e - m^2 + (m^2-q^2)*d/q ≤ w := by
  have := sm_lin h (m^2) 0 1 (-2*m) (-2*q - (m^2-q^2)/q) (fun u hu => by
    rcases le_total u q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      have key : m^2 + 0*u + 1*(u-q)^2 + -2*m*0 + (-2*q - (m^2-q^2)/q)*(q-u)
          = u*(m^2 - q*(q-u))/q := by field_simp; ring
      rw [key]
      apply div_nonneg _ hq.le
      apply mul_nonneg hu.1
      nlinarith [hu.1]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      nlinarith [sq_nonneg (u-q-m)])
  have e2 : (m^2-q^2)*d/q = (m^2-q^2)/q*d := by ring
  rw [e2]; linarith

/-- Projection of a mean above the reference down to the reference, preserving the deficit. -/
lemma sm_project {q r w e d : ℝ} (h : ScalarMoments q r w e d) (hq : 0 < q) (hq3 : q ≤ 1/3)
    (hr : q < r) : ∃ w', w' ≤ w ∧ ScalarMoments q q w' d d := by
  obtain ⟨hd_eq, he, hd, hr0, hr1, hw, hl⟩ := sm_facts h
  have hed : d ≤ e := by linarith
  rcases le_or_gt d (q/2) with hdq | hdq
  · refine ⟨4*d^2, ?_, ?_⟩
    · have := hl (2*d); nlinarith
    · have h1 := sm_dirac q (q - 2*d) ⟨by linarith, by linarith⟩
      have h2 := sm_dirac q (q + 2*d) ⟨by linarith, by linarith⟩
      have hm := sm_mix h1 h2 (t := 1/2) (by norm_num) (by norm_num)
      convert hm using 1
      · ring
      · ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · have hexc := sm_exc h hq.le (by linarith)
    have hdlt : d < q := by nlinarith
    have hqd : 0 < q - d := by linarith
    set v := q^2/(q-d) with hv
    have hv1 : v ≤ 1 := by
      rw [hv, div_le_one hqd]; nlinarith
    have hvq : q ≤ v := by
      rw [hv, le_div_iff₀ hqd]; nlinarith
    set m := d*q/(q-d) with hmdef
    have hmq : q ≤ m := by rw [hmdef, le_div_iff₀ hqd]; nlinarith
    have hsp := sm_sparse h hq m (by nlinarith)
    refine ⟨q^2*d/(q-d), ?_, ?_⟩
    · have key : 2*q*d + 2*m*d - m^2 + (m^2-q^2)*d/q = q^2*d/(q-d) := by
        rw [hmdef]; field_simp; ring
      have : 2*m*d ≤ 2*m*e := by nlinarith
      linarith
    · have h1 := sm_dirac q 0 ⟨le_rfl, by norm_num⟩
      have h2 := sm_dirac q v ⟨by linarith, hv1⟩
      have hm := sm_mix h1 h2 (t := d/q) (div_nonneg hd hq.le) (by rw [div_le_one hq]; linarith)
      convert hm using 1
      · rw [hv]; field_simp; ring
      · rw [hv]; field_simp; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), hv]; field_simp; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; field_simp; ring

end ResW
namespace ResW
open IdentityTesting39.ExactRadius

lemma tc_nonneg {q r : ℝ} (h : 0 ≤ r + q) : 0 ≤ triangularCost q r :=
  div_nonneg (sq_nonneg _) h

lemma cc_nonneg {q w : ℝ} (h : 0 ≤ w) : 0 ≤ collisionCost q w :=
  div_nonneg (sq_nonneg _) (by positivity)

lemma tc_self (q : ℝ) : triangularCost q q = 0 := by simp [triangularCost]

lemma tc_mix {q r t : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    triangularCost q (t*r + (1-t)*q) ≤ t * triangularCost q r := by
  unfold triangularCost
  have hnum : (t*r + (1-t)*q - q)^2 = t^2*(r-q)^2 := by ring
  rw [hnum]
  rcases eq_or_lt_of_le ht0 with ht | ht
  · subst ht; simp
  rcases eq_or_lt_of_le (add_nonneg hr hq) with hs | hs
  · have hr0 : r = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hr0; subst hq0; simp
  have hD : t*(r+q) ≤ t*r + (1-t)*q + q := by nlinarith
  calc t^2*(r-q)^2/(t*r + (1-t)*q + q) ≤ t^2*(r-q)^2/(t*(r+q)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = t*((r-q)^2/(r+q)) := by field_simp

lemma cc_mix {q w t : ℝ} (hw : 0 ≤ w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    collisionCost q (t*w) ≤ t * collisionCost q w := by
  unfold collisionCost
  rcases eq_or_lt_of_le ht0 with ht | ht
  · subst ht; simp
  rcases eq_or_lt_of_le hw with hw0 | hw0
  · subst hw0; simp
  have hD : t*(q^2+w) ≤ q^2 + t*w := by nlinarith [sq_nonneg q]
  calc (t*w)^2/(q^2+t*w) ≤ (t*w)^2/(t*(q^2+w)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = t*(w^2/(q^2+w)) := by field_simp

lemma cc_mono {q a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : collisionCost q a ≤ collisionCost q b := by
  unfold collisionCost
  rcases eq_or_lt_of_le ha with h0 | h0
  · subst h0; simp; positivity
  have hb : 0 < b := lt_of_lt_of_le h0 hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : a^2*q^2 ≤ b^2*q^2 := by gcongr
  have h3 : 0 ≤ a*b*(b-a) := mul_nonneg (mul_nonneg ha hb.le) (sub_nonneg.mpr hab)
  have h2 : a^2*b ≤ b^2*a := by nlinarith
  nlinarith

lemma cc_scale {q w c : ℝ} (hw : 0 ≤ w) (hc : 1 ≤ c) :
    collisionCost q (c*w) ≤ c^2 * collisionCost q w := by
  unfold collisionCost
  rcases eq_or_lt_of_le hw with hw0 | hw0
  · subst hw0; simp
  have hD : q^2 + w ≤ q^2 + c*w := by nlinarith
  calc (c*w)^2/(q^2+c*w) ≤ (c*w)^2/(q^2+w) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = c^2*(w^2/(q^2+w)) := by ring

lemma tc_cs {q ρ : ℝ} (hq : 0 ≤ q) (hρ : 0 ≤ ρ) : (q-ρ)^2 ≤ triangularCost q ρ * (ρ+q) := by
  unfold triangularCost
  rcases eq_or_lt_of_le (add_nonneg hρ hq) with hs | hs
  · have : ρ = 0 := by linarith
    have : q = 0 := by linarith
    subst_vars; simp
  rw [div_mul_cancel₀ _ hs.ne']; nlinarith

lemma sm_dle {q r w e d : ℝ} (h : ScalarMoments q r w e d) (hq : 0 ≤ q) : d ≤ q := by
  have := sm_lin h q 0 0 0 (-1) (fun u hu => by
    have : max (q-u) 0 ≤ q := max_le (by linarith [hu.1]) hq
    linarith)
  linarith

lemma coord_prep {q r w e d t : ℝ} (h : ScalarMoments q r w e d) (hq0 : 0 ≤ q) (hq1 : q < 1/8)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ ρ ω η, ScalarMoments q ρ ω η (t*d) ∧ ρ ≤ q ∧ 0 ≤ ρ ∧
      triangularCost q ρ ≤ triangularCost q r ∧ collisionCost q ω ≤ collisionCost q w ∧ 0 ≤ ω := by
  obtain ⟨-, he, hd, hr0, hr1, hw, -⟩ := sm_facts h
  have hdir : ScalarMoments q q 0 0 0 := by
    have := sm_dirac q q ⟨hq0, by linarith⟩
    simpa using this
  have hmix0 := sm_mix h hdir ht0.le ht1
  have hmix : ScalarMoments q (t*r + (1-t)*q) (t*w) (t*e) (t*d) := by
    convert hmix0 using 1 <;> ring
  have hT := tc_mix hq0 hr0 ht0.le ht1 (q := q)
  have hTr : 0 ≤ triangularCost q r := tc_nonneg (by linarith)
  have hΦ := cc_mix hw ht0.le ht1 (q := q)
  have hΦw : 0 ≤ collisionCost q w := cc_nonneg hw
  rcases le_or_gt (t*r + (1-t)*q) q with hle | hgt
  · refine ⟨t*r + (1-t)*q, t*w, t*e, hmix, hle, by nlinarith, ?_, ?_, by positivity⟩
    · nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le hq0 with hq | hq
    · subst hq
      have hd0 : d = 0 := le_antisymm (sm_dle h le_rfl) hd
      refine ⟨0, 0, 0, ?_, le_rfl, le_rfl, by rw [tc_self]; exact hTr, ?_, le_rfl⟩
      · have := sm_dirac 0 0 ⟨le_rfl, by norm_num⟩
        simpa [hd0] using this
      · simpa [collisionCost] using hΦw
    · obtain ⟨w', hw', hp⟩ := sm_project hmix hq (by linarith) hgt
      have hw'0 : 0 ≤ w' := (sm_facts hp).2.2.2.2.2.1
      refine ⟨q, w', t*d, hp, le_rfl, hq0, by rw [tc_self]; exact hTr, ?_, hw'0⟩
      calc collisionCost q w' ≤ collisionCost q (t*w) := cc_mono hw'0 hw'
        _ ≤ t * collisionCost q w := hΦ
        _ ≤ collisionCost q w := by nlinarith

end ResW
namespace ResW
open IdentityTesting39.ExactRadius

lemma choose_R {ι : Type} [DecidableEq ι] (q d : ι → ℝ) (L : Finset ι)
    (hq : ∀ i ∈ L, 0 < q i ∧ q i < 1/8) (hd : ∀ i ∈ L, 0 ≤ d i) (hL : 1/4 ≤ ∑ i ∈ L, q i) :
    ∃ R ⊆ L, 1/4 ≤ ∑ i ∈ R, q i ∧ (∑ i ∈ R, q i) < 3/8 ∧
      (∑ i ∈ R, d i) * (∑ i ∈ L, q i) ≤ (∑ i ∈ R, q i) * (∑ i ∈ L, d i) := by
  induction L using Finset.strongInduction with
  | H L ih =>
  by_cases hs : ∑ i ∈ L, q i < 3/8
  · exact ⟨L, subset_rfl, hL, hs, by rw [mul_comm]⟩
  push_neg at hs
  have hne : L.Nonempty := by
    rcases Finset.eq_empty_or_nonempty L with h | h
    · subst h; simp at hs; linarith
    · exact h
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image L (fun i => d i / q i) hne
  set L' := L.erase m with hL'
  have hsplitq : ∑ i ∈ L, q i = q m + ∑ i ∈ L', q i := (Finset.add_sum_erase L q hm).symm
  have hsplitd : ∑ i ∈ L, d i = d m + ∑ i ∈ L', d i := (Finset.add_sum_erase L d hm).symm
  have hqm := hq m hm
  have hL'q : 1/4 ≤ ∑ i ∈ L', q i := by linarith
  obtain ⟨R, hRL', hR1, hR2, hA⟩ := ih L' (Finset.erase_ssubset hm)
    (fun i hi => hq i (Finset.mem_of_mem_erase hi)) (fun i hi => hd i (Finset.mem_of_mem_erase hi))
    hL'q
  refine ⟨R, hRL'.trans (Finset.erase_subset m L), hR1, hR2, ?_⟩
  have hrat : (∑ i ∈ L', d i) * q m ≤ d m * ∑ i ∈ L', q i := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi' := Finset.mem_of_mem_erase hi
    have h1 := hmax i hi'
    have hqi := (hq i hi').1
    rw [div_le_div_iff₀ hqi hqm.1] at h1
    linarith
  have hB : (∑ i ∈ L', d i) * (∑ i ∈ L, q i) ≤ (∑ i ∈ L', q i) * (∑ i ∈ L, d i) := by
    rw [hsplitq, hsplitd]; nlinarith
  have hRnn : 0 ≤ ∑ i ∈ R, q i := by linarith
  have hLnn : 0 ≤ ∑ i ∈ L, q i := by linarith
  have hL'pos : 0 < ∑ i ∈ L', q i := by linarith
  have h1 := mul_le_mul_of_nonneg_right hA hLnn
  have h2 := mul_le_mul_of_nonneg_left hB hRnn
  have h3 : (∑ i ∈ R, d i) * (∑ i ∈ L, q i) * (∑ i ∈ L', q i) ≤
      (∑ i ∈ R, q i) * (∑ i ∈ L, d i) * (∑ i ∈ L', q i) := by nlinarith
  exact le_of_mul_le_mul_right h3 hL'pos

lemma sum_collapsed {ι : Type} [Fintype ι] [DecidableEq ι] (R : Finset ι)
    (F : CollapsedLabels R → ℝ) :
    ∑ a, F a = F none + ∑ i, (if h : i ∈ R then 0 else F (some ⟨i, h⟩)) := by
  rw [Fintype.sum_option]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ Rᶜ) (fun i _ hi => by
    simp only [Finset.mem_compl, not_not] at hi; simp [hi])]
  rw [Finset.sum_subtype (Rᶜ) (p := fun i => i ∉ R) (fun i => by simp)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp [a.2]

lemma sum_erase_none {ι : Type} [Fintype ι] [DecidableEq ι] (R : Finset ι)
    (F : CollapsedLabels R → ℝ) :
    ∑ a ∈ Finset.univ.erase none, F a = ∑ i, (if h : i ∈ R then 0 else F (some ⟨i, h⟩)) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_collapsed]; ring

end ResW

open ResW IdentityTesting39.ExactRadius in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (ε n j : ℝ) (x : MomentFamily ι)
    (hq : ProbabilityVector q) (hε : 0 < ε)
    (hdiff : ∀ i, q i < 1/8) (hsmall : ε ≤ 1/256) (hn : 0 ≤ n)
    (hx : x ∈ feasibleMoments q ε .all) (hcost : objective q .all n x ≤ j) :
    ∃ R : Finset ι,
      1/4 ≤ ∑ i ∈ R, q i ∧ (∑ i ∈ R, q i) < 3/8 ∧
      ∃ y ∈ feasibleMoments (collapsedReference q R) ε (.deficit none),
        objective (collapsedReference q R) (.deficit none) n y ≤ 256*j := by
  obtain ⟨hsm, hr0, hrsum, -, hdε⟩ := hx
  have hqnn : ∀ i, 0 ≤ q i := fun i => hq.1 i
  have hq1 : ∑ i, q i = 1 := hq.2
  have hsm' : ∀ i, ScalarMoments (q i) (x i 0) (x i 1) (x i 2) (x i 3) :=
    fun i => hsm i (by simp [quadraticCoords])
  have hdε' : ε ≤ ∑ i, x i 3 := by simpa [quadraticCoords] using hdε
  set D := ∑ i, x i 3 with hDdef
  have hDpos : 0 < D := lt_of_lt_of_le hε hdε'
  set t := ε / D with htdef
  have ht0 : 0 < t := div_pos hε hDpos
  have ht1 : t ≤ 1 := (div_le_one hDpos).mpr hdε'
  choose ρ ω η hprep using fun i => coord_prep (hsm' i) (hqnn i) (hdiff i) ht0 ht1
  set δ : ι → ℝ := fun i => t * x i 3 with hδdef
  have hδnn : ∀ i, 0 ≤ δ i := fun i => mul_nonneg ht0.le (sm_facts (hsm' i)).2.2.1
  have hδsum : ∑ i, δ i = ε := by
    simp only [hδdef]; rw [← Finset.mul_sum, htdef, div_mul_cancel₀ _ hDpos.ne']
  have hδsq : ∀ i, δ i ^ 2 ≤ ω i := fun i => sm_dsq (hprep i).1
  set M := ∑ i, triangularCost (q i) (x i 0) with hMdef
  set C := ∑ i, collisionCost (q i) (x i 1) with hCdef
  have hTx : ∀ i, 0 ≤ triangularCost (q i) (x i 0) := fun i => tc_nonneg (by linarith [hr0 i, hqnn i])
  have hwx : ∀ i, 0 ≤ x i 1 := fun i => (sm_facts (hsm' i)).2.2.2.2.2.1
  have hΦx : ∀ i, 0 ≤ collisionCost (q i) (x i 1) := fun i => cc_nonneg (hwx i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => hTx i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => hΦx i)
  -- the light set L
  set L := Finset.univ.filter (fun i => 0 < q i ∧ δ i < q i / 8) with hLdef
  have hnotL : ∀ i, i ∉ L → q i ≤ 8 * δ i := by
    intro i hi
    simp only [hLdef, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hi
    rcases hi with h | h
    · linarith [hqnn i, hδnn i]
    · linarith
  have hqLc : ∑ i ∈ Lᶜ, q i ≤ 1/32 := by
    calc ∑ i ∈ Lᶜ, q i ≤ ∑ i ∈ Lᶜ, 8 * δ i :=
          Finset.sum_le_sum (fun i hi => hnotL i (Finset.mem_compl.mp hi))
      _ ≤ ∑ i, 8 * δ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by linarith [hδnn i])
      _ = 8 * ε := by rw [← Finset.mul_sum, hδsum]
      _ ≤ 1/32 := by linarith
  have hqL : 31/32 ≤ ∑ i ∈ L, q i := by
    have := Finset.sum_add_sum_compl L q; linarith
  obtain ⟨R, hRL, hR1, hR2, hratio⟩ := choose_R q δ L
    (fun i hi => by
      simp only [hLdef, Finset.mem_filter] at hi; exact ⟨hi.2.1, hdiff i⟩)
    (fun i _ => hδnn i) (by linarith)
  set dL := ∑ i ∈ L, δ i with hdLdef
  set dR := ∑ i ∈ R, δ i with hdRdef
  set Q0 := ∑ i ∈ R, q i with hQ0def
  have hdR0 : 0 ≤ dR := Finset.sum_nonneg (fun i _ => hδnn i)
  have hdRL : dR ≤ 12/31 * dL := by
    have hdL0 : 0 ≤ dL := Finset.sum_nonneg (fun i _ => hδnn i)
    nlinarith
  set K := dL / (dL - dR) with hKdef
  have hK : K * (dL - dR) = dL ∧ 0 ≤ K ∧ K ≤ 2 := by
    have hdL0 : 0 ≤ dL := Finset.sum_nonneg (fun i _ => hδnn i)
    rcases eq_or_lt_of_le hdL0 with h | h
    · have : dR = 0 := by linarith
      rw [hKdef, ← h, this]; simp
    · have hpos : 0 < dL - dR := by linarith
      refine ⟨div_mul_cancel₀ _ hpos.ne', div_nonneg h.le hpos.le, ?_⟩
      rw [hKdef, div_le_iff₀ hpos]; linarith
  obtain ⟨hKe, hK0, hK2⟩ := hK
  -- the head shift
  set Δ := ∑ i, (if i ∈ L then 0 else q i - ρ i) with hΔdef
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg (fun i _ => by
    split_ifs
    · exact le_rfl
    · linarith [(hprep i).2.1])
  let y : MomentFamily (CollapsedLabels R) := fun a => match a with
    | none => ![Q0 + Δ, 0, 0, 0]
    | some i => if i.val ∈ L then ![q i, 4*K^2*δ i^2, K*δ i, K*δ i]
        else ![ρ i, ω i, η i, δ i]
  have hy0 : y none = ![Q0 + Δ, 0, 0, 0] := rfl
  have hys : ∀ i : {i // i ∉ R}, y (some i) = if i.val ∈ L then ![q i, 4*K^2*δ i^2, K*δ i, K*δ i]
        else ![ρ i, ω i, η i, δ i] := fun i => rfl
  have hQs : ∀ i : {i // i ∉ R}, collapsedReference q R (some i) = q i := fun i => rfl
  have hQn : collapsedReference q R none = Q0 := rfl
  -- local law on L \ R
  have hloc : ∀ i, i ∈ L → ScalarMoments (q i) (q i) (4*K^2*δ i^2) (K*δ i) (K*δ i) := by
    intro i hi
    simp only [hLdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hKd : 2*K*δ i ≤ q i / 2 := by nlinarith [hδnn i]
    have hKd0 : 0 ≤ K*δ i := mul_nonneg hK0 (hδnn i)
    have h1 := sm_dirac (q i) (q i - 2*K*δ i) ⟨by linarith, by linarith [hdiff i]⟩
    have h2 := sm_dirac (q i) (q i + 2*K*δ i) ⟨by linarith [hqnn i], by linarith [hdiff i]⟩
    have hm := sm_mix h1 h2 (t := 1/2) (by norm_num) (by norm_num)
    convert hm using 1
    · ring
    · ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  refine ⟨R, hR1, hR2, y, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- scalar moments on the tail
    intro a ha
    cases a with
    | none => simp [quadraticCoords] at ha
    | some i =>
      rw [hys, hQs]
      split_ifs with hiL
      · simpa using hloc i hiL
      · simpa using (hprep i).1
  · intro a
    cases a with
    | none => simp only [hy0]; simp; linarith
    | some i =>
      rw [hys]; split_ifs
      · simp [hqnn i]
      · simpa using (hprep i).2.2.1
  · -- total mean
    rw [sum_collapsed]
    simp only [hy0, hys]
    simp only [Matrix.cons_val_zero]
    have hpt : ∀ i, (if i ∈ R then q i else 0) + (if i ∈ L then 0 else q i - ρ i) +
        (if h : i ∈ R then 0 else (if i ∈ L then ![q i, 4*K^2*δ i^2, K*δ i, K*δ i]
          else ![ρ i, ω i, η i, δ i]) 0) = q i := by
      intro i
      by_cases hiR : i ∈ R
      · have hiL : i ∈ L := hRL hiR
        simp [hiR, hiL]
      · by_cases hiL : i ∈ L
        · simp [hiR, hiL]
        · simp [hiR, hiL]
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      hq1] at this
    rw [hQ0def, hΔdef, ← this]
  · intro a ha
    cases a with
    | none => simp [hy0]
    | some i => simp [quadraticCoords] at ha
  · -- radius
    show ε ≤ ∑ a ∈ quadraticCoords (Branch.deficit (none : CollapsedLabels R)), y a 3
    simp only [quadraticCoords]
    rw [sum_erase_none]
    simp only [hys]
    have hpt : ∀ i, (if h : i ∈ R then 0 else (if i ∈ L then ![q i, 4*K^2*δ i^2, K*δ i, K*δ i]
          else ![ρ i, ω i, η i, δ i]) 3) =
        δ i + (if i ∈ L then (K-1)*δ i else 0) - (if i ∈ R then K*δ i else 0) := by
      intro i
      by_cases hiR : i ∈ R
      · have hiL : i ∈ L := hRL hiR
        simp [hiR, hiL]; ring
      · by_cases hiL : i ∈ L
        · simp [hiR, hiL]; ring
        · simp [hiR, hiL]
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, hδsum]
    have e1 : ∑ i ∈ L, (K-1)*δ i = (K-1)*dL := by rw [hdLdef, Finset.mul_sum]
    have e2 : ∑ i ∈ R, K*δ i = K*dR := by rw [hdRdef, Finset.mul_sum]
    rw [e1, e2]
    have : (K-1)*dL - K*dR = 0 := by linarith
    linarith
  · -- objective
    have hTQ : ∀ i, 0 ≤ triangularCost (q i) (ρ i) :=
      fun i => tc_nonneg (by linarith [(hprep i).2.2.1, hqnn i])
    have hcompl : ∀ h : ι → ℝ, ∑ i, (if i ∈ L then 0 else h i) = ∑ i ∈ Lᶜ, h i := by
      intro h
      rw [← Finset.sum_compl_add_sum L, Finset.sum_eq_zero (s := L) (fun i hi => by simp [hi]),
        add_zero]
      exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])
    have hΔsq : Δ^2 ≤ M/16 := by
      set f : ι → ℝ := fun i => if i ∈ L then 0 else Real.sqrt (triangularCost (q i) (ρ i)) with hf
      set g : ι → ℝ := fun i => if i ∈ L then 0 else Real.sqrt (ρ i + q i) with hg
      have hle : Δ ≤ ∑ i, f i * g i := by
        rw [hΔdef]; apply Finset.sum_le_sum; intro i _
        by_cases hiL : i ∈ L
        · simp [f, g, hiL]
        · simp only [f, g, hiL, if_false]
          rw [← Real.sqrt_mul (hTQ i)]
          have := tc_cs (hqnn i) (hprep i).2.2.1
          exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by linarith))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
      have hf2 : ∑ i, f i ^ 2 ≤ M := by
        rw [hMdef]; apply Finset.sum_le_sum; intro i _
        by_cases hiL : i ∈ L
        · simp [f, hiL, hTx i]
        · simp only [f, hiL, if_false]; rw [Real.sq_sqrt (hTQ i)]; exact (hprep i).2.2.2.1
      have hg2 : ∑ i, g i ^ 2 ≤ 1/16 := by
        have : ∑ i, g i ^ 2 = ∑ i, (if i ∈ L then 0 else ρ i + q i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hiL : i ∈ L
          · simp [g, hiL]
          · simp only [g, hiL, if_false]
            rw [Real.sq_sqrt (by linarith [(hprep i).2.2.1, hqnn i])]
        rw [this, hcompl]
        calc ∑ i ∈ Lᶜ, (ρ i + q i) ≤ ∑ i ∈ Lᶜ, 2 * q i :=
              Finset.sum_le_sum (fun i _ => by linarith [(hprep i).2.1])
          _ = 2 * ∑ i ∈ Lᶜ, q i := by rw [Finset.mul_sum]
          _ ≤ 1/16 := by linarith
      have hg0 : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      calc Δ^2 ≤ (∑ i, f i * g i)^2 := pow_le_pow_left₀ hΔ0 hle 2
        _ ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := hcs
        _ ≤ M * (1/16) := mul_le_mul hf2 hg2 hg0 hM0
        _ = M/16 := by ring
    have hhead : triangularCost Q0 (Q0 + Δ) ≤ M/8 := by
      unfold triangularCost
      rw [show Q0 + Δ - Q0 = Δ by ring]
      calc Δ^2/(Q0+Δ+Q0) ≤ Δ^2/(1/2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
        _ ≤ M/8 := by linarith
    have hmean : meanCost (collapsedReference q R) y ≤ M/8 + M := by
      unfold meanCost
      rw [sum_collapsed]
      refine add_le_add (by simpa [hy0, hQn] using hhead) ?_
      rw [hMdef]; apply Finset.sum_le_sum; intro i _
      by_cases hiR : i ∈ R
      · simp [hiR, hTx i]
      · rw [dif_neg hiR, hys, hQs]
        by_cases hiL : i ∈ L
        · simp [hiL, tc_self, hTx i]
        · simp [hiL]; exact (hprep i).2.2.2.1
    have hquad : quadraticCost (collapsedReference q R) (.deficit none) y ≤ 256 * C := by
      unfold quadraticCost
      simp only [quadraticCoords]
      rw [sum_erase_none, hCdef, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      by_cases hiR : i ∈ R
      · simp [hiR]; linarith [hΦx i]
      · rw [dif_neg hiR, hys, hQs]
        by_cases hiL : i ∈ L
        · simp only [hiL, if_true, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hω := (hprep i).2.2.2.2.2
          have hK4 : K^2 ≤ 4 := by
            have := pow_le_pow_left₀ hK0 hK2 2; norm_num at this; exact this
          have h4 : 4*K^2*δ i^2 ≤ 16 * ω i := by
            calc 4*K^2*δ i^2 ≤ 4*4*δ i^2 := by gcongr
              _ ≤ 16 * ω i := by linarith [hδsq i]
          calc collisionCost (q i) (4*K^2*δ i^2) ≤ collisionCost (q i) (16 * ω i) :=
                cc_mono (by positivity) h4
            _ ≤ 16^2 * collisionCost (q i) (ω i) := cc_scale hω (by norm_num)
            _ ≤ 256 * collisionCost (q i) (x i 1) := by
                have := (hprep i).2.2.2.2.1; norm_num; linarith
        · simp only [hiL, if_false, Matrix.cons_val_one, Matrix.cons_val_zero]
          have := (hprep i).2.2.2.2.1; linarith [hΦx i]
    have hcost' : max (n * M) (n^2 * C) ≤ j := by
      have : objective q .all n x = max (n * M) (n^2 * C) := by
        simp [objective, meanCost, quadraticCost, quadraticCoords, hMdef, hCdef]
      rw [← this]; exact hcost
    unfold objective
    apply max_le
    · calc n * meanCost (collapsedReference q R) y ≤ n * (M/8 + M) :=
            mul_le_mul_of_nonneg_left hmean hn
        _ ≤ 256 * (n * M) := by
            rw [show n*(M/8+M) = 9/8*(n*M) by ring]; linarith [mul_nonneg hn hM0]
        _ ≤ 256 * j := by linarith [le_max_left (n * M) (n^2 * C)]
    · calc n^2 * quadraticCost (collapsedReference q R) (.deficit none) y ≤ n^2 * (256 * C) :=
            mul_le_mul_of_nonneg_left hquad (sq_nonneg n)
        _ = 256 * (n^2 * C) := by ring
        _ ≤ 256 * j := by linarith [le_max_right (n * M) (n^2 * C)]
