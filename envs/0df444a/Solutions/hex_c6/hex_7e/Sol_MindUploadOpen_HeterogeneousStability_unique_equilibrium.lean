-- Prove2me | solution 1 for MindUploadOpen.HeterogeneousStability.unique_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:38.007721+00:00
-- url     : https://prove2.me/submissions/d807c56a-6744-4218-9a7c-ec14a1cb97e8

import Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability

open MindUploadOpen.HeterogeneousStability

namespace P04HS

lemma clip_key (a b : ℝ) :
    0 ≤ (clipped a - clipped b) * ((a - b) - (clipped a - clipped b)) := by
  unfold clipped
  simp only [max_def, min_def]
  split_ifs <;> nlinarith

lemma clip_lip (a b : ℝ) : (clipped a - clipped b) ^ 2 ≤ (a - b) ^ 2 := by
  have := clip_key a b
  nlinarith [sq_nonneg ((a - b) - (clipped a - clipped b))]

lemma clip_tau {s g τ : ℝ} (hτ : 0 < τ) (h : clipped (s + τ * g) = s) :
    clipped (s + g) = s := by
  unfold clipped at *
  simp only [max_def, min_def] at *
  split_ifs at * <;> nlinarith

lemma clip_nonneg (z : ℝ) : 0 ≤ clipped z := le_max_left _ _

lemma clip_le_one (z : ℝ) : clipped z ≤ 1 := max_le zero_le_one (min_le_right _ _)

lemma clip_cont : Continuous clipped :=
  continuous_const.max (continuous_id.min continuous_const)

lemma drift_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d z : State n) (i : Fin n) :
    ∑ j, driftMatrix W d i j * z j = (∑ j, W i j * z j) - d i * z i := by
  simp [driftMatrix, Matrix.sub_apply, Matrix.diagonal_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul]

lemma sum_sub' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : State n) (i : Fin n) :
    ∑ j, M i j * (x - y) j = (∑ j, M i j * x j) - ∑ j, M i j * y j := by
  simp [mul_sub, Finset.sum_sub_distrib]

noncomputable def Qf {n : ℕ} (p : State n) (A : Matrix (Fin n) (Fin n) ℝ) (z : State n) : ℝ :=
  ∑ i, p i * z i * (∑ j, A i j * z j)

noncomputable def Rf {n : ℕ} (p d : State n) (A : Matrix (Fin n) (Fin n) ℝ) (z : State n) : ℝ :=
  ∑ i, p i / d i * (∑ j, A i j * z j) ^ 2

lemma inner_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (z : State n) (i : Fin n) :
    ∑ j, A i j * (c • z) j = c * ∑ j, A i j * z j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma Qf_smul {n : ℕ} (p : State n) (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (z : State n) :
    Qf p A (c • z) = c ^ 2 * Qf p A z := by
  unfold Qf
  simp only [inner_smul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma Rf_smul {n : ℕ} (p d : State n) (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (z : State n) :
    Rf p d A (c • z) = c ^ 2 * Rf p d A z := by
  unfold Rf
  simp only [inner_smul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma Rf_nonneg {n : ℕ} (p d : State n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i) (z : State n) : 0 ≤ Rf p d A z :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (hp i).le (hd i).le) (sq_nonneg _))

lemma exists_tau {n : ℕ} (hn : 0 < n) (p d : State n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (hQ : ∀ z : State n, z ≠ 0 → Qf p A z < 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ z : State n, z ≠ 0 → τ * Rf p d A z < -2 * Qf p A z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hSc : IsCompact (Metric.sphere (0 : State n) 1) := isCompact_sphere _ _
  have hSne : (Metric.sphere (0 : State n) 1).Nonempty :=
    ⟨fun _ => 1, mem_sphere_zero_iff_norm.mpr (by rw [pi_norm_const]; simp)⟩
  have hQc : Continuous (Qf p A) := by unfold Qf; fun_prop
  have hRc : Continuous (Rf p d A) := by unfold Rf; fun_prop
  obtain ⟨zQ, hzQ, hQmax⟩ := hSc.exists_isMaxOn hSne hQc.continuousOn
  obtain ⟨zR, hzR, hRmax⟩ := hSc.exists_isMaxOn hSne hRc.continuousOn
  have hzQ0 : zQ ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hzQ; exact zero_ne_one hzQ
  have hmpos : 0 < -Qf p A zQ := by have := hQ zQ hzQ0; linarith
  have hK : 0 ≤ Rf p d A zR := Rf_nonneg p d A hp hd zR
  refine ⟨(-Qf p A zQ) / (Rf p d A zR + 1), by positivity, ?_⟩
  intro z hz
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwS : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : State n) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hzw : z = ‖z‖ • (‖z‖⁻¹ • z) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h1 : Qf p A (‖z‖⁻¹ • z) ≤ Qf p A zQ := isMaxOn_iff.mp hQmax _ hwS
  have h2 : Rf p d A (‖z‖⁻¹ • z) ≤ Rf p d A zR := isMaxOn_iff.mp hRmax _ hwS
  have hR0 := Rf_nonneg p d A hp hd (‖z‖⁻¹ • z)
  set m := -Qf p A zQ with hm
  set K := Rf p d A zR with hKdef
  set w := ‖z‖⁻¹ • z with hw
  rw [hzw, Qf_smul, Rf_smul]
  have hr2 : 0 < ‖z‖ ^ 2 := by positivity
  have hτ : m / (K + 1) * K < m := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  have hτ0 : 0 < m / (K + 1) := by positivity
  calc m / (K + 1) * (‖z‖ ^ 2 * Rf p d A w)
      ≤ m / (K + 1) * (‖z‖ ^ 2 * K) := by gcongr
    _ = ‖z‖ ^ 2 * (m / (K + 1) * K) := by ring
    _ < ‖z‖ ^ 2 * m := by gcongr
    _ ≤ ‖z‖ ^ 2 * (-Qf p A w) := by gcongr; linarith
    _ < -2 * (‖z‖ ^ 2 * Qf p A w) := by nlinarith

lemma term_le (p d z g τ ca cb a b : ℝ) (hp : 0 < p) (hd : 0 < d)
    (hab : a - b = d * z + τ * g) (hl : (ca - cb) ^ 2 ≤ (a - b) ^ 2) :
    p * d * (ca / d - cb / d) ^ 2 ≤ p * d * z ^ 2 + 2 * τ * (p * z * g) + τ ^ 2 * (p / d * g ^ 2) := by
  have e1 : p * d * (ca / d - cb / d) ^ 2 = p / d * (ca - cb) ^ 2 := by
    field_simp
  have e2 : p * d * z ^ 2 + 2 * τ * (p * z * g) + τ ^ 2 * (p / d * g ^ 2)
      = p / d * (d * z + τ * g) ^ 2 := by
    field_simp; ring
  rw [e1, e2, ← hab]
  exact mul_le_mul_of_nonneg_left hl (div_nonneg hp.le hd.le)

end P04HS

open P04HS in
theorem solution
    (n : ℕ) (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) (d u : State n)
    (hd : PositiveLeak d) (hLDS : DiagonallyStable (driftMatrix W d)) :
    ∃! e : State n, rateField W d u e = 0 := by
  obtain ⟨p, hp, hQ⟩ := hLDS
  have hQ' : ∀ z : State n, z ≠ 0 → Qf p (driftMatrix W d) z < 0 := hQ
  -- uniqueness
  have uniq : ∀ x y : State n, rateField W d u x = 0 → rateField W d u y = 0 → x = y := by
    intro x y hx hy
    by_contra hxy
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hneg := hQ' (x - y) hz
    have hnn : 0 ≤ Qf p (driftMatrix W d) (x - y) := by
      apply Finset.sum_nonneg
      intro i _
      have ex := congrFun hx i
      have ey := congrFun hy i
      simp only [rateField, Pi.zero_apply] at ex ey
      rw [drift_sum, sum_sub']
      have key := clip_key ((∑ j, W i j * x j) + u i) ((∑ j, W i j * y j) + u i)
      set Sx := ∑ j, W i j * x j
      set Sy := ∑ j, W i j * y j
      have cx : clipped (Sx + u i) = d i * x i := by linarith
      have cy : clipped (Sy + u i) = d i * y i := by linarith
      rw [cx, cy] at key
      simp only [Pi.sub_apply]
      have hdi := hd i
      have key' : 0 ≤ d i * ((x i - y i) * ((Sx - Sy) - d i * (x i - y i))) := by
        have e : (d i * x i - d i * y i) * ((Sx + u i - (Sy + u i)) - (d i * x i - d i * y i))
            = d i * ((x i - y i) * ((Sx - Sy) - d i * (x i - y i))) := by ring
        rw [← e]; exact key
      have ht : 0 ≤ (x i - y i) * ((Sx - Sy) - d i * (x i - y i)) := by
        by_contra h
        push Not at h
        have := mul_neg_of_pos_of_neg hdi h
        linarith
      have e2 : p i * (x i - y i) * ((Sx - Sy) - d i * (x i - y i))
          = p i * ((x i - y i) * ((Sx - Sy) - d i * (x i - y i))) := by ring
      rw [e2]
      exact mul_nonneg (hp i).le ht
    linarith
  -- existence
  obtain ⟨τ, hτ, hτR⟩ := exists_tau hn p d (driftMatrix W d) hp hd hQ'
  let Φ : State n → State n := fun x i =>
    clipped (d i * x i + τ * ((∑ j, driftMatrix W d i j * x j) + u i)) / d i
  let V : State n → ℝ := fun z => ∑ i, p i * d i * z i ^ 2
  have hstrict : ∀ x y : State n, x ≠ y → V (Φ x - Φ y) < V (x - y) := by
    intro x y hxy
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hR := hτR (x - y) hz
    have hQz := hQ' (x - y) hz
    have hle : V (Φ x - Φ y) ≤ V (x - y) + 2 * τ * Qf p (driftMatrix W d) (x - y)
        + τ ^ 2 * Rf p d (driftMatrix W d) (x - y) := by
      have hsum : V (x - y) + 2 * τ * Qf p (driftMatrix W d) (x - y)
          + τ ^ 2 * Rf p d (driftMatrix W d) (x - y)
          = ∑ i, (p i * d i * (x - y) i ^ 2
              + 2 * τ * (p i * (x - y) i * (∑ j, driftMatrix W d i j * (x - y) j))
              + τ ^ 2 * (p i / d i * (∑ j, driftMatrix W d i j * (x - y) j) ^ 2)) := by
        simp only [V, Qf, Rf, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsum]
      apply Finset.sum_le_sum
      intro i _
      exact term_le (p i) (d i) ((x - y) i) (∑ j, driftMatrix W d i j * (x - y) j) τ _ _
        (d i * x i + τ * ((∑ j, driftMatrix W d i j * x j) + u i))
        (d i * y i + τ * ((∑ j, driftMatrix W d i j * y j) + u i))
        (hp i) (hd i) (by rw [sum_sub']; simp only [Pi.sub_apply]; ring) (clip_lip _ _)
    have : 0 < τ * (-2 * Qf p (driftMatrix W d) (x - y) - τ * Rf p d (driftMatrix W d) (x - y)) :=
      mul_pos hτ (by linarith)
    nlinarith
  have hΦc : Continuous Φ := by
    apply continuous_pi
    intro i
    exact (clip_cont.comp (by fun_prop)).div_const _
  let box : Set (State n) := Set.univ.pi (fun i => Set.Icc (0 : ℝ) (1 / d i))
  have hboxc : IsCompact box := isCompact_univ_pi (fun i => isCompact_Icc)
  have hΦbox : ∀ x, Φ x ∈ box := by
    intro x
    refine Set.mem_univ_pi.mpr (fun i => ⟨div_nonneg (clip_nonneg _) (hd i).le, ?_⟩)
    exact div_le_div_of_nonneg_right (clip_le_one _) (hd i).le
  have hfc : Continuous (fun x => V (Φ x - x)) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (((continuous_apply i).comp (hΦc.sub continuous_id)).pow 2))
  obtain ⟨x0, -, hmin⟩ := hboxc.exists_isMinOn ⟨Φ 0, hΦbox 0⟩ hfc.continuousOn
  have hfix : Φ x0 = x0 := by
    by_contra hne
    have h1 := hstrict (Φ x0) x0 hne
    have h2 := isMinOn_iff.mp hmin (Φ x0) (hΦbox x0)
    linarith
  have heq : rateField W d u x0 = 0 := by
    funext i
    have hi := congrFun hfix i
    simp only [Φ] at hi
    have hdi := hd i
    have hc : clipped (d i * x0 i + τ * ((∑ j, driftMatrix W d i j * x0 j) + u i))
        = d i * x0 i := by
      rw [div_eq_iff hdi.ne'] at hi; linarith
    have := clip_tau hτ hc
    rw [drift_sum] at this
    have e : d i * x0 i + ((∑ j, W i j * x0 j) - d i * x0 i + u i)
        = (∑ j, W i j * x0 j) + u i := by ring
    rw [e] at this
    simp only [rateField, Pi.zero_apply]
    linarith
  exact ⟨x0, heq, fun y hy => uniq y x0 hy heq⟩
