-- Prove2me | solution 1 for DynThreshRD.cellini_reduction
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:00.010934+00:00
-- url     : https://prove2.me/submissions/267183be-d49f-4aba-8d38-a43dd61c35b6

import Definitions.hex_51.hex_fa.Def_DynThreshRD_Cellini

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Preorder DynThreshRD
open scoped ENNReal

private lemma continuation_meas (M : Model) (c : ℝ) (t : ℕ) (s : PHist t) (a : Bool) :
    Measurable (fun y : ℝ => contLaw M c (t + 1) (Fin.snoc s ((c : EReal), a, y))) := by
  refine (Kernel.measurable (Kernel.traj (X := fun _ => Obs) (trajKernel M c) (t+1))).comp ?_
  apply measurable_pi_lambda
  intro i
  by_cases h : i.1 = 0
  · simp only [liftHist, dif_pos h]; exact measurable_const
  · simp only [liftHist, dif_neg h]
    have hm (j : Fin (t+1)) : Measurable (fun y : ℝ =>
        (Fin.snoc s ((c : EReal), a, y) : PHist (t+1)) j) := by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc]; exact measurable_const
    exact hm _

private instance forced_prob (M : Model) (c : ℝ) (t : ℕ) (s : PHist t) (a : Bool) :
    IsProbabilityMeasure (forcedLaw M c t s c a) := by
  apply isProbabilityMeasure_bind (continuation_meas M c t s a).aemeasurable
  exact ae_of_all _ fun _ => by unfold contLaw; infer_instance

private lemma action_meas : Measurable (fun o : Obs => if o.2.1 then (1 : ℝ) else 0) := by
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) <;> exact measurable_const

private lemma fixed_past (M : Model) (c : ℝ) (t : ℕ) (s : PHist t) (a : Bool)
    (i : ℕ) (hi : i < t) :
    (∫ ω, At ω i ∂forcedLaw M c t s c a) = if (s ⟨i, hi⟩).2.1 then 1 else 0 := by
  let pr := fun ω : ℕ → Obs => ω (i+1)
  have hm : Measurable pr := measurable_pi_apply _
  have he (y : ℝ) : (contLaw M c (t+1) (Fin.snoc s ((c : EReal), a, y))).map pr =
      Measure.dirac (s ⟨i, hi⟩) := by
    let j : Iic (t+1) := ⟨i+1, mem_Iic.mpr (by omega)⟩
    have hp : pr = (fun p : Iic (t+1) → Obs => p j) ∘ frestrictLe (π := fun _ : ℕ => Obs) (t+1) := rfl
    rw [hp, ← Measure.map_map (show Measurable (fun p : Iic (t+1) → Obs => p j) from
      measurable_pi_apply _) (measurable_frestrictLe (X := fun _ : ℕ => Obs) (t+1)),
      contLaw, Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self,
      Kernel.id_apply, Measure.map_dirac]
    congr 1
    simp only [liftHist, j, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    exact Fin.snoc_castSucc _ _ ⟨i, hi⟩
  have hv : (forcedLaw M c t s c a).map pr = Measure.dirac (s ⟨i, hi⟩) := by
    ext B hB
    rw [Measure.map_apply hm hB, forcedLaw,
      Measure.bind_apply (hm hB) (continuation_meas M c t s a).aemeasurable]
    simp_rw [← Measure.map_apply hm hB, he]
    simp
  have h := integral_map (μ := forcedLaw M c t s c a) hm.aemeasurable action_meas.aestronglyMeasurable
  rw [hv, integral_dirac] at h
  exact h.symm

private lemma action_bound (ω : ℕ → Obs) (i : ℕ) : ‖At ω i‖ ≤ 1 := by
  unfold At; split <;> simp

private lemma action_int (μ : Measure (ℕ → Obs)) [IsProbabilityMeasure μ] (i : ℕ) :
    Integrable (fun ω => At ω i) μ :=
  Integrable.of_bound (action_meas.comp (measurable_pi_apply (i+1))).aestronglyMeasurable 1
    (ae_of_all _ fun ω => action_bound ω i)

private lemma action_series {γ : ℝ} (hγ : DiscountOK ⊤ γ) (t : ℕ)
    (μ : Measure (ℕ → Obs)) [IsProbabilityMeasure μ] :
    HasSum (fun j => γ ^ j * ∫ ω, At ω (t + j) ∂μ)
      (∫ ω, retFrom ⊤ γ .A t ω ∂μ) := by
  let F := fun j : ℕ => fun ω => γ ^ j * At ω (t + j)
  have hi (j : ℕ) : Integrable (F j) μ := (action_int μ _).const_mul _
  have hs : Summable (fun j => ∫ ω, ‖F j ω‖ ∂μ) := by
    apply (summable_geometric_of_lt_one hγ.1.le (hγ.2.2 rfl)).of_norm_bounded
    intro j
    have hb : ∀ᵐ ω ∂μ, ‖‖F j ω‖‖ ≤ γ ^ j := by
      filter_upwards with ω
      rw [norm_norm, show F j ω = _ from rfl, norm_mul, Real.norm_of_nonneg (pow_nonneg hγ.1.le _)]
      exact mul_le_of_le_one_right (pow_nonneg hγ.1.le _) (action_bound ω _)
    simpa using norm_integral_le_of_norm_le_const hb
  simpa only [F, integral_const_mul, retFrom, if_pos le_top, Resp.at] using
    hasSum_integral_of_summable_integral_norm hi hs

private lemma outcome_series {γ : ℝ} (hγ : DiscountOK ⊤ γ) (t : ℕ)
    (μ : Measure (ℕ → Obs)) (h : ∫⁻ ω, absRetFrom ⊤ γ .Y t ω ∂μ < ∞) :
    (∀ j, Integrable (fun ω => Yt ω (t + j)) μ) ∧
    HasSum (fun j => γ ^ j * ∫ ω, Yt ω (t + j) ∂μ)
      (∫ ω, retFrom ⊤ γ .Y t ω ∂μ) := by
  let F := fun j : ℕ => fun ω => γ ^ j * Yt ω (t + j)
  have hm (j : ℕ) : Measurable (F j) := by unfold F Yt; fun_prop
  have hs : (∑' j : ℕ, ∫⁻ ω, ‖F j ω‖ₑ ∂μ) < ∞ := by
    rw [← lintegral_tsum (fun j => (hm j).enorm.aemeasurable)]
    simpa only [F, enorm_mul, Real.enorm_of_nonneg (pow_nonneg hγ.1.le _),
      absRetFrom, if_pos le_top, Resp.at] using h
  have hi (j : ℕ) : Integrable (F j) μ :=
    ⟨(hm j).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ((ENNReal.le_tsum j).trans_lt hs)⟩
  have hs' : Summable (fun j => ∫ ω, ‖F j ω‖ ∂μ) := by
    simp_rw [fun j => integral_norm_eq_lintegral_enorm (hi j).1]
    exact ENNReal.summable_toReal hs.ne
  refine ⟨fun j => ?_, ?_⟩
  · simpa only [F, inv_mul_cancel_left₀ (pow_ne_zero j hγ.1.ne')] using (hi j).const_mul (γ ^ j)⁻¹
  · simpa only [F, integral_const_mul, retFrom, if_pos le_top, Resp.at] using
      hasSum_integral_of_summable_integral_norm hi hs'

private lemma eps_mean (θ : ℕ → ℝ) (k : ℕ) (μ : Measure (ℕ → Obs)) [IsProbabilityMeasure μ]
    (h : Integrable (fun ω => Yt ω k) μ) :
    (∫ ω, cellEps θ ω k ∂μ) = (∫ ω, Yt ω k ∂μ) -
      ∑ m ∈ range (k + 1), θ m * ∫ ω, At ω (k - m) ∂μ := by
  have hi (m : ℕ) (_ : m ∈ range (k+1)) : Integrable (fun ω => θ m * At ω (k-m)) μ :=
    (action_int μ _).const_mul _
  unfold cellEps
  rw [integral_sub h (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp only [integral_const_mul]

private lemma jump (M : Model) {γ c : ℝ} {θ : ℕ → ℝ} (hγ : DiscountOK ⊤ γ)
    (hθ : CelliniModel M γ c θ) (t : ℕ) : ∀ᵐ ω ∂law M c,
    dQ M ⊤ γ c .Y t (St ω t) = (∑' m : ℕ, γ ^ m * θ m) * dQ M ⊤ γ c .A t (St ω t) := by
  filter_upwards [hθ.2 t] with ω hw
  let s := St ω t
  let μ := fun a => forcedLaw M c t s c a
  have hμ (a : Bool) : IsProbabilityMeasure (μ a) := forced_prob M c t s a
  have hy (a : Bool) := outcome_series hγ t (μ a) (hw.1 a)
  have ha (a : Bool) := action_series hγ t (μ a)
  let d := fun i : ℕ => (∫ ω', At ω' i ∂μ true) - ∫ ω', At ω' i ∂μ false
  have hp (i : ℕ) (hi : i < t) : d i = 0 := by
    unfold d μ
    rw [fixed_past M c t s true i hi, fixed_past M c t s false i hi, sub_self]
  have e (j : ℕ) : (∫ ω', Yt ω' (t+j) ∂μ true) - (∫ ω', Yt ω' (t+j) ∂μ false) =
      ∑ m ∈ range (j+1), θ m * d (t + (j-m)) := by
    have hh := hw.2 j
    change (∫ ω', cellEps θ ω' (t+j) ∂μ true) = ∫ ω', cellEps θ ω' (t+j) ∂μ false at hh
    rw [eps_mean θ _ _ ((hy true).1 j), eps_mean θ _ _ ((hy false).1 j)] at hh
    calc
      _ = ∑ m ∈ range (t+j+1), θ m * d (t+j-m) := by
        simp only [d, mul_sub, sum_sub_distrib]; linarith
      _ = ∑ m ∈ range (j+1), θ m * d (t+j-m) := by
        symm
        refine sum_subset (range_mono (by omega)) ?_
        intro m hm hn
        simp only [mem_range] at hm hn
        rw [hp _ (by omega), mul_zero]
      _ = _ := by
        apply sum_congr rfl
        intro m hm
        rw [Nat.add_sub_assoc (Nat.le_of_lt_succ (mem_range.mp hm))]
  have hA : HasSum (fun j : ℕ => γ ^ j * d (t+j)) (dQ M ⊤ γ c .A t s) := by
    simp only [d, mul_sub]
    exact (ha true).sub (ha false)
  have hY := (hy true).2.sub (hy false).2
  have hnorm : Summable (fun m : ℕ => ‖γ ^ m * θ m‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ.1.le _)] using hθ.1
  have hconv := hasSum_sum_range_mul_of_summable_norm hnorm hA.summable.norm
  rw [hA.tsum_eq] at hconv
  refine HasSum.unique hY ?_
  refine hconv.congr_fun ?_
  intro j
  rw [← mul_sub, e j, Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have hle := Nat.le_of_lt_succ (mem_range.mp hm)
  have hpow : γ ^ j = γ ^ m * γ ^ (j-m) := by rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  ring

theorem solution (M : Model) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (θ : ℕ → ℝ)
    (hγ : DiscountOK ⊤ γ) (hf : IsRunningDensity M ⊤ f)
    (hθ : CelliniModel M γ c θ) (hden : gradSum M ⊤ γ c f .A ≠ 0) :
    ratio9 M ⊤ γ c f = ∑' t : ℕ, γ ^ t * θ t := by
  let C := ∑' t : ℕ, γ ^ t * θ t
  rw [ratio9, div_eq_iff hden]
  change gradSum M ⊤ γ c f .Y = C * gradSum M ⊤ γ c f .A
  simp only [gradSum, dsum, if_pos le_top]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro t
  rw [mul_left_comm C, ← integral_const_mul C]
  congr 1
  apply integral_congr_ae
  filter_upwards [jump M hγ hθ t] with ω hw
  rw [hw, mul_assoc]
