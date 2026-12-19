-- Prove2me | solution 1 for DynThreshRD.variance_discount_bound
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:02.729498+00:00
-- url     : https://prove2.me/submissions/a70982fa-6d2e-4c9e-b04b-3762deb37938

import Definitions.hex_3a.hex_1f.Def_DynThreshRD_Regularity
import Definitions.hex_80.hex_6b.Def_DynThreshRD_DiscountConstants

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset DynThreshRD
open scoped ENNReal Topology

noncomputable section

private abbrev PathRD := ℕ → Obs
private abbrev DensityRD := (t : ℕ) → PHist t → ℝ → ℝ

private lemma st_meas (t : ℕ) : Measurable (fun ω => St ω t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private lemma ret_meas (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) : Measurable (retFrom T γ R t) := by
  unfold retFrom
  apply Measurable.tsum
  intro j
  by_cases h : ((t+j : ℕ) : ℕ∞) ≤ T
  · simp only [if_pos h]
    apply Measurable.const_mul
    cases R with
    | Y => unfold Resp.at Yt; fun_prop
    | A =>
      unfold Resp.at At
      exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
        measurable_const measurable_const
  · simp only [if_neg h]; exact measurable_const

private lemma density_meas {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD}
    {Bf Bm : (t : ℕ) → PHist t → ℝ} (hf : IsRunningDensity M T f)
    (h6 : Assumption6 M T γ c f Bf Bm) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Measurable (fun s => f t s c) := by
  obtain ⟨η, hη, _, _, he, _⟩ := h6
  let D := fun x : ℝ => fun s => ((M.kZ t s) (Set.Ioc (c : EReal) (x : EReal))).toReal / (x - c)
  refine measurable_of_tendsto_metrizable' (f := D) (𝓝[>] c) (fun x => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact ((M.kZ t).measurable_coe measurableSet_Ioc).ennreal_toReal.div_const _
  intro s
  have hc := ((he t ht).2.2 s).1.1.continuousOn
  have hn : Set.Icc (c - η) (c + η) ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  have hm : StronglyMeasurableAtFilter (f t s) (𝓝 c) :=
    ⟨_, hn, hc.aestronglyMeasurable measurableSet_Icc⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (a := c) IntervalIntegrable.refl hm
    (hc.continuousAt hn)
  refine (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE c)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with x hx hx'
  have hcx : c < x := hx
  have hsub : Set.Ioc c x ⊆ Set.Icc (c-η) (c+η) := fun z hz =>
    ⟨le_trans (by linarith) hz.1.le, hz.2.trans hx'.2⟩
  have hm' : AEStronglyMeasurable (f t s) (volume.restrict (Set.Ioc c x)) :=
    (hc.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have heq := (hf t ht s).2 (Set.Ioc c x) measurableSet_Ioc
  rw [EReal.image_coe_Ioc] at heq
  unfold D
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le hcx.le,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hf t ht s).1) hm', heq]

private def follow (M : Model) (c : ℝ) (t : ℕ) (a : Bool) (p : PathRD × ℝ) :=
  contLaw M c (t+1) (Fin.snoc (St p.1 t) ((c : EReal), a, p.2))

private lemma follow_meas (M : Model) (c : ℝ) (t : ℕ) (a : Bool) : Measurable (follow M c t a) := by
  refine (Kernel.measurable (Kernel.traj (X := fun _ => Obs) (trajKernel M c) (t+1))).comp ?_
  apply measurable_pi_lambda
  intro i
  by_cases h : i.1 = 0
  · simp only [liftHist, dif_pos h]; exact measurable_const
  · simp only [liftHist, dif_neg h]
    have hh (j : Fin (t+1)) : Measurable (fun p : PathRD × ℝ =>
        (Fin.snoc (St p.1 t) ((c : EReal), a, p.2) : PHist (t+1)) j) := by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc, St]; fun_prop
    exact hh _

private def forcedK (M : Model) (c : ℝ) (t : ℕ) (a : Bool) : Kernel PathRD PathRD :=
  ⟨fun ω => forcedLaw M c t (St ω t) c a, by
    refine Measure.measurable_of_measurable_coe _ (fun B hB => ?_)
    let k : Kernel PathRD ℝ := (M.kY t).comap (fun ω => (St ω t, (c : EReal), a))
      ((st_meas t).prodMk measurable_const)
    have hk : IsMarkovKernel k := by unfold k; infer_instance
    have hm : Measurable (fun p => follow M c t a p B) :=
      (Measure.measurable_coe hB).comp (follow_meas M c t a)
    have e : (fun ω => forcedLaw M c t (St ω t) c a B) = fun ω =>
        ∫⁻ y, follow M c t a (ω, y) B ∂k ω := by
      funext ω
      exact Measure.bind_apply hB ((follow_meas M c t a).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    rw [e]
    exact hm.lintegral_kernel_prod_right' (κ := k)⟩

private instance forcedK_prob (M : Model) (c : ℝ) (t : ℕ) (a : Bool) : IsMarkovKernel (forcedK M c t a) := by
  constructor
  intro ω
  change IsProbabilityMeasure (forcedLaw M c t (St ω t) c a)
  unfold forcedLaw
  apply isProbabilityMeasure_bind
  · exact ((follow_meas M c t a).comp (measurable_const.prodMk measurable_id)).aemeasurable
  · exact ae_of_all _ fun _ => by unfold contLaw; infer_instance

private lemma mean_square {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {Y : X → ℝ} (hY : MemLp Y 2 μ) :
    μ.real Set.univ * ((∫ x, Y x ∂μ) / μ.real Set.univ)^2 ≤ ∫ x, (Y x)^2 ∂μ := by
  let m := (∫ x, Y x ∂μ) / μ.real Set.univ
  by_cases h : μ.real Set.univ = 0
  · rw [h, zero_mul]; exact integral_nonneg (fun _ => sq_nonneg _)
  have he : m * μ.real Set.univ = ∫ x, Y x ∂μ := div_mul_cancel₀ _ h
  have hi := (hY.integrable (by norm_num)).const_mul (2*m)
  have hp : (∫ x, 2*m * Y x - m^2 ∂μ) ≤ ∫ x, (Y x)^2 ∂μ := by
    apply integral_mono (hi.sub (integrable_const _)) hY.integrable_sq
    intro x; change 2*m * Y x - m^2 ≤ (Y x)^2; nlinarith [sq_nonneg (Y x - m)]
  rw [integral_sub hi (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, ← he] at hp
  change μ.real Set.univ * m ^ 2 ≤ _
  linarith

private def wt (T : ℕ∞) (γ : ℝ) (j : ℕ) : ℝ := if (j : ℕ∞) ≤ T then γ ^ j else 0

private lemma summable_wt {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) : Summable (wt T γ) := by
  by_cases ht : T = ⊤
  · unfold wt
    simpa only [ht, if_pos le_top] using summable_geometric_of_lt_one h.1.le (h.2.2 ht)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht
    apply summable_of_ne_finset_zero (s := range (m+1))
    intro j hj
    have h' : ¬j ≤ m := by simp only [mem_range] at hj; omega
    simp [wt, ← hm, h']

private lemma wt_bounds {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) (j : ℕ) :
    0 ≤ wt T γ j ∧ wt T γ j ≤ 1 := by
  unfold wt
  split
  · exact ⟨pow_nonneg h.1.le _, pow_le_one₀ h.1.le h.2.1⟩
  · simp

private lemma cpos {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) : 0 < C1 γ T := by
  have hs := (summable_wt h).sum_le_tsum {0} (fun i _ => (wt_bounds h i).1)
  change 0 < ∑' i, wt T γ i
  apply lt_of_lt_of_le _ hs
  simp [wt]

private lemma wt_tail {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) (t : ℕ) :
    C1 γ T ≤ (t : ℝ) + (if (t : ℕ∞) ≤ T then γ ^ t * C1 γ (T - t) else 0) := by
  change (∑' i, wt T γ i) ≤ _
  rw [← (summable_wt h).sum_add_tsum_nat_add t]
  apply add_le_add
  · simpa using sum_le_sum (s := range t) (fun i _ => (wt_bounds h i).2)
  · apply le_of_eq
    by_cases ht : (t : ℕ∞) ≤ T
    · rw [if_pos ht, C1, ← tsum_mul_left]
      apply tsum_congr
      intro j
      have he : ((j+t : ℕ) : ℕ∞) ≤ T ↔ (j : ℕ∞) ≤ T - t := by
        rw [ENat.natCast_add]
        exact (show (j : ℕ∞) + t ≤ T ↔ (j : ℕ∞) + t ≤ T - t + t by rw [tsub_add_cancel_of_le ht]).trans
          (ENat.add_le_add_iff_right (ENat.natCast_ne_top t))
      unfold wt
      simp only [he]
      split <;> simp [pow_add, mul_comm]
    · rw [if_neg ht]
      have he (j : ℕ) : wt T γ (j+t) = 0 :=
        if_neg (fun hj => ht ((ENat.natCast_le_natCast.mpr (Nat.le_add_left _ _)).trans hj))
      simp only [he, tsum_zero]

private lemma sq_discount {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) : DiscountOK T (γ^2) := by
  refine ⟨sq_pos_of_pos h.1, pow_le_one₀ h.1.le h.2.1, fun ht => ?_⟩
  exact pow_lt_one₀ h.1.le (h.2.2 ht) (by decide)

private lemma sum_compare {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) : C1 (γ^2) T ≤ C1 γ T := by
  refine (summable_wt (sq_discount h)).tsum_le_tsum ?_ (summable_wt h)
  intro j
  unfold wt
  split
  · exact pow_le_pow_left₀ (sq_nonneg γ) (by nlinarith [h.1, h.2.1]) j
  · exact le_rfl

private lemma c2_lower {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) : C1 γ T ≤ 8 * C2 γ T := by
  let S := C1 γ T
  have hs : 0 < S := cpos h
  let b := fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ (2*t) * C1 γ (T-t) ^ 2 / S ^ 2 else 0
  have hb (t) : 0 ≤ b t := by
    unfold b; split
    · exact div_nonneg (mul_nonneg (pow_nonneg h.1.le _) (sq_nonneg _)) (sq_nonneg _)
    · exact le_rfl
  have hsum : Summable b := by
    apply (summable_wt (sq_discount h)).of_norm_bounded
    intro t
    rw [Real.norm_of_nonneg (hb t)]
    unfold b wt
    split
    · have ht' : DiscountOK (T-t) γ := by
        refine ⟨h.1, h.2.1, fun hc => h.2.2 (top_le_iff.mp ?_)⟩
        rw [← hc]; exact tsub_le_self
      have hl : C1 γ (T-t) ≤ S := by
        apply (summable_wt ht').tsum_le_tsum _ (summable_wt h)
        intro j
        unfold wt
        split
        · rename_i hle
          rw [if_pos (hle.trans tsub_le_self)]
        · split <;> [exact pow_nonneg h.1.le _; exact le_rfl]
      rw [pow_mul, div_le_iff₀ (sq_pos_of_pos hs)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cpos ht').le hl _) (pow_nonneg (sq_nonneg _) _)
    · exact le_rfl
  let n := ⌈S / 2⌉₊
  have hh (t : ℕ) (ht : t ∈ range n) : 1/4 ≤ b t := by
    have hlt : (t : ℝ) < S/2 := Nat.lt_ceil.mp (mem_range.mp ht)
    have he := wt_tail h t
    change S ≤ _ at he
    split at he
    · rename_i hi
      have hd : S/2 ≤ γ^t * C1 γ (T-t) := by linarith
      unfold b
      rw [if_pos hi, Nat.mul_comm, pow_mul, ← mul_pow, le_div_iff₀ (sq_pos_of_pos hs)]
      exact (show 1/4 * S^2 = (S/2)^2 by ring).trans_le (pow_le_pow_left₀ (by positivity) hd _)
    · linarith
  have hn : S/2 ≤ (n : ℝ) := Nat.le_ceil _
  have hl := (sum_le_sum hh).trans (hsum.sum_le_tsum _ (fun i _ => hb i))
  simp only [sum_const, card_range, nsmul_eq_mul] at hl
  change S ≤ 8 * ∑' i, b i
  linarith

private def series (T : ℕ∞) (γ : ℝ) (g : ℕ → ℝ) (t : ℕ) :=
  if (t : ℕ∞) ≤ T then γ ^ t * g t else 0

private lemma series_bound {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) {g : ℕ → ℝ} {C : ℝ}
    (hg : ∀ t : ℕ, (t : ℕ∞) ≤ T → |g t| ≤ C) :
    Summable (series T γ g) ∧ |dsum T γ g| ≤ C1 γ T * C := by
  have hb (i : ℕ) : ‖series T γ g i‖ ≤ wt T γ i * C := by
    unfold series wt
    split
    · rename_i hi
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h.1.le _)]
      exact mul_le_mul_of_nonneg_left (hg i hi) (pow_nonneg h.1.le _)
    · simp
  have hs := (summable_wt h).mul_right C
  have hi := hs.of_norm_bounded hb
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hi.norm).trans ((hi.norm.tsum_le_tsum hb hs).trans_eq tsum_mul_right)

private lemma series_lower {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) {g : ℕ → ℝ} {C : ℝ}
    (hg : ∀ t : ℕ, (t : ℕ∞) ≤ T → C ≤ g t) (hs : Summable (series T γ g)) :
    C1 γ T * C ≤ dsum T γ g := by
  change (∑' t, wt T γ t) * C ≤ _
  rw [← tsum_mul_right]
  apply ((summable_wt h).mul_right C).tsum_le_tsum _ hs
  intro i
  unfold series wt
  split
  · rename_i hi
    exact mul_le_mul_of_nonneg_left (hg _ hi) (pow_nonneg h.1.le _)
  · simp

private lemma L2_square {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : X → ℝ) :
    eLpNorm Y 2 μ ^ 2 = ∫⁻ x, ‖Y x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  simpa using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) (∫⁻ x, ‖Y x‖ₑ ^ 2 ∂μ)

private lemma response_meas (R : Resp) (i : ℕ) : Measurable (fun ω => R.at ω i) := by
  cases R with
  | Y => unfold Resp.at Yt; fun_prop
  | A =>
    unfold Resp.at At
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const measurable_const

private lemma future_bound {T : ℕ∞} {γ M : ℝ} (h : DiscountOK T γ) (hM : 0 < M)
    (μ : Measure PathRD) [IsProbabilityMeasure μ] (R : Resp) (t : ℕ)
    (hy : ∀ j : ℕ, ((t+j : ℕ) : ℕ∞) ≤ T → ∫⁻ z, ‖Yt z (t+j)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal M) :
    MemLp (retFrom T γ R t) 2 μ ∧
      (∫ z, retFrom T γ R t z ^ 2 ∂μ) ≤ (C1 γ T * (M+1)) ^ 2 := by
  let g := fun (j : ℕ) (z : PathRD) => if ((t+j : ℕ) : ℕ∞) ≤ T then γ^j * R.at z (t+j) else 0
  have hm (j) : Measurable (g j) := by
    by_cases hj : ((t+j : ℕ) : ℕ∞) ≤ T
    · simp only [g, if_pos hj]; exact (response_meas R _).const_mul _
    · simp only [g, if_neg hj]; exact measurable_const
  have hb (j : ℕ) : eLpNorm (g j) 2 μ ≤ ENNReal.ofReal (wt T γ j) * ENNReal.ofReal (M+1) := by
    by_cases hj : ((t+j : ℕ) : ℕ∞) ≤ T
    · have hj' : (j : ℕ∞) ≤ T := (ENat.natCast_le_natCast.mpr (Nat.le_add_left _ _)).trans hj
      have he : g j = γ^j • (fun z => R.at z (t+j)) := by
        funext; simp only [g, if_pos hj, Pi.smul_apply, smul_eq_mul]
      rw [he, eLpNorm_const_smul, Real.enorm_of_nonneg (pow_nonneg h.1.le _), wt, if_pos hj']
      apply mul_le_mul_right
      apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp
      rw [L2_square, ← ENNReal.ofReal_pow (by positivity)]
      cases R with
      | Y => exact (hy j hj).trans (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg M]))
      | A =>
        apply le_trans (b := (∫⁻ _ : PathRD, (1 : ℝ≥0∞) ∂μ))
        · apply lintegral_mono
          intro z
          change ‖At z (t+j)‖ₑ ^ 2 ≤ 1
          unfold At; split <;> simp
        · simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ (M+1)^2 by nlinarith [sq_nonneg M])
    · have he : g j = 0 := by funext; simp only [g, if_neg hj, Pi.zero_apply]
      rw [he, eLpNorm_zero]; exact bot_le
  have ht : (∑' j, eLpNorm (g j) 2 μ) ≤ ENNReal.ofReal (C1 γ T * (M+1)) := by
    refine (ENNReal.tsum_le_tsum hb).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => (wt_bounds h j).1)
      (summable_wt h), ENNReal.ofReal_mul (cpos h).le]
    rfl
  have ha := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun j => (hm j).aestronglyMeasurable (μ := μ)) (ht.trans_lt ENNReal.ofReal_lt_top).ne
  have hh : eLpNorm (retFrom T γ R t) 2 μ ≤ ENNReal.ofReal (C1 γ T * (M+1)) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => ∑ j ∈ range n, g j) ?_ ?_ ?_
    · refine Eventually.of_forall (fun n => ?_)
      exact (eLpNorm_sum_le (fun j _ => (hm j).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        ((ENNReal.sum_le_tsum (range n)).trans ht)
    · intro n
      have he : (∑ j ∈ range n, g j) = fun z => ∑ j ∈ range n, g j z := by funext; rw [Finset.sum_apply]
      rw [he]; exact (Finset.measurable_sum _ (fun j _ => hm j)).aestronglyMeasurable
    · filter_upwards [ha] with z hz
      simp only [Finset.sum_apply]
      exact hz.of_norm.tendsto_sum_tsum_nat
  refine ⟨⟨(ret_meas T γ R t).aestronglyMeasurable, hh.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have hs := ENNReal.pow_le_pow_left (n := 2) hh
  rw [L2_square, ← ENNReal.ofReal_pow (mul_nonneg (cpos h).le (by positivity))] at hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg (retFrom T γ R t z))
    ((ret_meas T γ R t).pow_const 2).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
  apply le_trans _ hs
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (retFrom T γ R t z ^ 2) ≤ ‖retFrom T γ R t z‖ₑ ^ 2
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma response_control {M : Model} {T : ℕ∞} {γ c Mb : ℝ} (hγ : DiscountOK T γ)
    (hb : BoundedFutureMoments M T c Mb) (hM : 0 < Mb) (t : ℕ) :
    ∀ᵐ ω ∂law M c, ∀ a R,
      MemLp (retFrom T γ R t) 2 (forcedK M c t a ω) ∧
      (∫ z, retFrom T γ R t z ^ 2 ∂forcedK M c t a ω) ≤ (C1 γ T * (Mb+1)) ^ 2 ∧
      |Q M T γ c R t (St ω t) c a| ≤ C1 γ T * (Mb+1) := by
  have hs : ∀ᵐ ω ∂law M c, ∀ j : ℕ, ((t+j : ℕ) : ℕ∞) ≤ T → ∀ a : Bool,
      ∫⁻ z, ‖Yt z (t+j)‖ₑ ^ 2 ∂forcedK M c t a ω ≤ ENNReal.ofReal Mb := by
    rw [ae_all_iff]
    intro j
    by_cases h : ((t+j : ℕ) : ℕ∞) ≤ T
    · exact (hb t j h).mono fun _ hh _ => hh
    · exact ae_of_all _ fun _ hj => (h hj).elim
  filter_upwards [hs] with ω hw
  intro a R
  have hf := future_bound hγ hM (forcedK M c t a ω) R t (fun j hj => hw j hj a)
  refine ⟨hf.1, hf.2, ?_⟩
  have hq := (mean_square _ hf.1).trans hf.2
  have hp := cpos hγ
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  simp only [probReal_univ, div_one, one_mul] at hq
  exact hq

private lemma cross_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Y A : X → ℝ} {a b B : ℝ} (hY : MemLp Y 2 μ) (hA : MemLp A 2 μ)
    (hy : (∫ x, Y x ^ 2 ∂μ) ≤ B^2) (ha : (∫ x, A x ^ 2 ∂μ) ≤ B^2)
    (hu : |a| ≤ 4*B) (hv : |b| ≤ 4*B) :
    |∫ x, (Y x - a) * (A x - b) ∂μ| ≤ 68*B^2 := by
  have hU : a^2 ≤ (4*B)^2 := sq_le_sq.mpr (hu.trans (le_abs_self _))
  have hV : b^2 ≤ (4*B)^2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  have h1 := hY.integrable_sq.const_mul 2
  have h2 := hA.integrable_sq.const_mul 2
  have h3 : Integrable (fun x => 2*Y x^2 + 2*A x^2) μ := h1.add h2
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (h3.add (integrable_const (2*a^2+2*b^2))) ?_)
  · erw [integral_add h3 (integrable_const _), integral_add h1 h2, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith
  · filter_upwards with x
    change ‖(Y x - a) * (A x - b)‖ ≤ 2*Y x^2 + 2*A x^2 + (2*a^2+2*b^2)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (Y x + a), sq_nonneg (A x + b),
      sq_nonneg (Y x - a - (A x - b)), sq_nonneg (Y x - a + (A x - b)),
      sq_nonneg (Y x - a), sq_nonneg (A x - b)]

private def scale (Mb flo fhi : ℝ) := (Mb+1)*fhi/flo
private def constV (Mb flo fhi : ℝ) (K : ℝ → ℝ) :=
  1088 * |xi2 K| * (scale Mb flo fhi)^2 * fhi / flo^2

private lemma dens_bounds {M : Model} {T : ℕ∞} {γ c flo fhi : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    (hγ : DiscountOK T γ) (hf : IsRunningDensity M T f) (h56 : Assumptions56 M T γ c f K)
    (hl : 0 < flo) (hd : DensityBoundsAt M T c f flo fhi) :
    (∀ t : ℕ, (t : ℕ∞) ≤ T → Measurable (fun ω => f t (St ω t) c) ∧
      Integrable (fun ω => f t (St ω t) c) (law M c) ∧
      flo ≤ ∫ ω, f t (St ω t) c ∂law M c) ∧
    Summable (series T γ (fun t => ∫ ω, f t (St ω t) c ∂law M c)) ∧
    C1 γ T * flo ≤ Fdens M T γ c f c := by
  obtain ⟨_, _, _, _, h6⟩ := h56
  have h (t : ℕ) (ht : (t : ℕ∞) ≤ T) : Measurable (fun ω => f t (St ω t) c) ∧
      Integrable (fun ω => f t (St ω t) c) (law M c) ∧
      flo ≤ ∫ ω, f t (St ω t) c ∂law M c := by
    have hm : Measurable (fun ω => f t (St ω t) c) := (density_meas hf h6 t ht).comp (st_meas t)
    have hi : Integrable (fun ω => f t (St ω t) c) (law M c) := by
      apply Integrable.of_bound hm.aestronglyMeasurable fhi
      filter_upwards [hd t ht] with ω hω
      rw [Real.norm_of_nonneg (hl.le.trans hω.1)]; exact hω.2
    refine ⟨hm, hi, ?_⟩
    simpa using integral_mono_ae (integrable_const flo) hi ((hd t ht).mono fun _ hω => hω.1)
  let g := fun t => ∫ ω, f t (St ω t) c ∂law M c
  have hs : Summable (series T γ g) := by
    apply (series_bound hγ (C := fhi) ?_).1
    intro t ht
    rw [abs_of_nonneg (hl.le.trans (h t ht).2.2)]
    simpa using integral_mono_ae (h t ht).2.1 (integrable_const fhi) ((hd t ht).mono fun _ hω => hω.2)
  exact ⟨h, hs, series_lower hγ (fun t ht => (h t ht).2.2) hs⟩

private lemma abs_prob {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} {B : ℝ} (h : ∀ᵐ x ∂μ, |g x| ≤ B) : |∫ x, g x ∂μ| ≤ B := by
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := B)
    (by simpa only [Real.norm_eq_abs] using h)

private lemma q_control {M : Model} {T : ℕ∞} {γ c Mb flo fhi : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    (hγ : DiscountOK T γ) (hf : IsRunningDensity M T f) (h56 : Assumptions56 M T γ c f K)
    (hm : 0 < Mb) (hl : 0 < flo) (hb : BoundedFutureMoments M T c Mb)
    (hd : DensityBoundsAt M T c f flo fhi) (R : Resp) (a : Bool) :
    (∀ t : ℕ, (t : ℕ∞) ≤ T → Integrable (fun ω => Q M T γ c R t (St ω t) c a * f t (St ω t) c) (law M c)
       ∧ |mta M T γ c f R t a| ≤ C1 γ T * scale Mb flo fhi) ∧
    Summable (series T γ (fun t => ∫ ω, Q M T γ c R t (St ω t) c a * f t (St ω t) c ∂law M c)) ∧
    |muRa M T γ c f R a c| ≤ C1 γ T * scale Mb flo fhi := by
  have hd' := dens_bounds hγ hf h56 hl hd
  have hC := cpos hγ
  let q := fun t ω => Q M T γ c R t (St ω t) c a * f t (St ω t) c
  let B := C1 γ T * (Mb+1) * fhi
  have hq (t : ℕ) (ht : (t : ℕ∞) ≤ T) : ∀ᵐ ω ∂law M c, |q t ω| ≤ B := by
    filter_upwards [response_control hγ hb hm t, hd t ht] with ω hw hdw
    unfold q
    rw [abs_mul, abs_of_pos (hl.trans_le hdw.1)]
    exact mul_le_mul (hw a R).2.2 hdw.2 (hl.le.trans hdw.1) (by positivity)
  have hq' (t : ℕ) (ht : (t : ℕ∞) ≤ T) := abs_prob (hq t ht)
  have hs := series_bound hγ hq'
  constructor
  · intro t ht
    constructor
    · have hmeas : Measurable (q t) :=
        ((ret_meas T γ R t).stronglyMeasurable.integral_kernel (κ := forcedK M c t a)).measurable.mul
          (hd'.1 t ht).1
      apply Integrable.of_bound hmeas.aestronglyMeasurable B
      simpa only [Real.norm_eq_abs] using hq t ht
    · have hden := (hd'.1 t ht).2.2
      unfold mta
      rw [abs_div, abs_of_pos (hl.trans_le hden)]
      refine (div_le_div₀ ((abs_nonneg _).trans (hq' t ht)) (hq' t ht) hl hden).trans_eq ?_
      unfold B scale; ring
  · refine ⟨hs.1, ?_⟩
    have hl' := mul_pos hC hl
    unfold muRa
    rw [abs_div, abs_of_pos (hl'.trans_le hd'.2.2)]
    refine (div_le_div₀ ((abs_nonneg _).trans hs.2) hs.2 hl' hd'.2.2).trans_eq ?_
    unfold B scale; field_simp

private lemma uniform_cov {M : Model} {T : ℕ∞} {γ c Mb flo fhi : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    (hγ : DiscountOK T γ) (hf : IsRunningDensity M T f) (h56 : Assumptions56 M T γ c f K)
    (hm : 0 < Mb) (hl : 0 < flo) (hu : flo ≤ fhi) (hb : BoundedFutureMoments M T c Mb)
    (hd : DensityBoundsAt M T c f flo fhi) (G H : Resp) :
    |VGH M T γ c f K G H| ≤ constV Mb flo fhi K * C2 γ T := by
  have hC := cpos hγ
  have hh := hl.trans_le hu
  let D := scale Mb flo fhi
  let B := C1 γ T * D
  have hD : Mb + 1 ≤ D := (le_div_iff₀ hl).mpr (mul_le_mul_of_nonneg_left hu (by positivity))
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hB : 0 < B := mul_pos hC hD'
  have hQ := q_control hγ hf h56 hm hl hb hd
  have htau (R : Resp) : |tauR M T γ c f R| ≤ 2*B := by
    unfold tauR dmu
    exact (abs_sub _ _).trans ((add_le_add (hQ R true).2.2 (hQ R false).2.2).trans_eq
      (by unfold B D; ring))
  have ha (R : Resp) (t : ℕ) (ht : (t : ℕ∞) ≤ T) (a : Bool) :
      |alphaR M T γ c f R t + bval a * tauR M T γ c f R| ≤ 4*B := by
    have hα : |alphaR M T γ c f R t| ≤ 2*B := by
      unfold alphaR
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have he := (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((hQ R true).1 t ht).2 ((hQ R false).1 t ht).2)) (htau R))
      change |mta M T γ c f R t true + mta M T γ c f R t false - tauR M T γ c f R| / 2 ≤ 2*B
      change _ ≤ B + B + 2 * B at he
      linarith
    have hbval : |bval a * tauR M T γ c f R| ≤ 2*B := by
      cases a <;> simp [bval, htau, hB.le]
    exact (abs_add_le _ _).trans ((add_le_add hα hbval).trans_eq (by ring))
  let g := fun (t : ℕ) => ∑ a : Bool, ∫ ω,
    condCross M T γ c f G H t (St ω t) a * f t (St ω t) c ∂law M c
  have hg (t : ℕ) (ht : (t : ℕ∞) ≤ T) : |g t| ≤ 136*B^2*fhi := by
    have hsingle (a : Bool) : |∫ ω, condCross M T γ c f G H t (St ω t) a * f t (St ω t) c ∂law M c| ≤
        68*B^2*fhi := by
      apply abs_prob
      filter_upwards [response_control hγ hb hm t, hd t ht] with ω hw hdw
      rw [abs_mul, abs_of_pos (hl.trans_le hdw.1)]
      refine mul_le_mul ?_ hdw.2 (hl.le.trans hdw.1) (by positivity)
      have he : (C1 γ T * (Mb+1))^2 ≤ B^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hD hC.le) _
      unfold condCross
      simp_rw [sub_sub]
      exact cross_bound (μ := forcedK M c t a ω) (hw a G).1 (hw a H).1 ((hw a G).2.1.trans he) ((hw a H).2.1.trans he)
        (ha G t ht a) (ha H t ht a)
    unfold g
    rw [Fintype.sum_bool]
    exact (abs_add_le _ _).trans ((add_le_add (hsingle true) (hsingle false)).trans_eq (by ring))
  have hsum := (series_bound (sq_discount hγ) hg).2
  have hden := (dens_bounds hγ hf h56 hl hd).2.2
  have hK : |xi2 K / Fdens M T γ c f c ^ 2| ≤ |xi2 K| / (C1 γ T * flo)^2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (Fdens M T γ c f c))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) hden _)
  have hz := (sum_compare hγ).trans (c2_lower hγ)
  unfold VGH
  rw [abs_mul]
  refine (mul_le_mul hK (hsum.trans (mul_le_mul_of_nonneg_right hz (by positivity)))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold constV B D
  field_simp; ring

private lemma jump_control {M : Model} {T : ℕ∞} {γ c Mb flo fhi q L : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    (hγ : DiscountOK T γ) (hf : IsRunningDensity M T f) (h56 : Assumptions56 M T γ c f K)
    (hm : 0 < Mb) (hl : 0 < flo) (hb : BoundedFutureMoments M T c Mb)
    (hd : DensityBoundsAt M T c f flo fhi) (hq : 0 < q) (hj : JumpBounds M T γ c q L) :
    q ≤ dmu M T γ c f .A c ∧ |ratio9 M T γ c f| ≤ L := by
  have hQ := q_control hγ hf h56 hm hl hb hd
  have hD := dens_bounds hγ hf h56 hl hd
  let F := Fdens M T γ c f c
  let d := fun t => ∫ ω, f t (St ω t) c ∂law M c
  let z := fun R a t ω => Q M T γ c R t (St ω t) c a * f t (St ω t) c
  let g := fun R t ω => dQ M T γ c R t (St ω t) * f t (St ω t) c
  let s := fun R t => ∫ ω, g R t ω ∂law M c
  have hF : 0 < F := (mul_pos (cpos hγ) hl).trans_le hD.2.2
  have hdiff (R) (t : ℕ) : g R t = z R true t - z R false t := by
    funext; simp [g, z, dQ, sub_mul]
  have hi (R) (t : ℕ) (ht : (t : ℕ∞) ≤ T) : Integrable (g R t) (law M c) := by
    rw [hdiff]; exact ((hQ R true).1 t ht).1.sub ((hQ R false).1 t ht).1
  have he (R) : series T γ (s R) = series T γ (fun t => ∫ ω, z R true t ω ∂law M c) -
      series T γ (fun t => ∫ ω, z R false t ω ∂law M c) := by
    funext t
    simp only [Pi.sub_apply, series]
    split
    · rename_i h
      have e : s R t = (∫ ω, z R true t ω ∂law M c) - ∫ ω, z R false t ω ∂law M c := by
        unfold s; rw [hdiff]
        exact integral_sub ((hQ R true).1 t h).1 ((hQ R false).1 t h).1
      rw [e, mul_sub]
    · simp
  have hs (R) : Summable (series T γ (s R)) := by
    rw [he]; exact (hQ R true).2.1.sub (hQ R false).2.1
  have hgrad : gradSum M T γ c f .A = (∑' t, series T γ (s .A) t) := rfl
  have hid : dmu M T γ c f .A c = gradSum M T γ c f .A / F := by
    rw [hgrad, he]
    have e := (hQ .A true).2.1.tsum_sub (hQ .A false).2.1
    unfold dmu muRa
    rw [← sub_div]
    exact congrArg (fun x => x/F) e.symm
  have hA : q * F ≤ gradSum M T γ c f .A := by
    apply hasSum_le _ (hD.2.1.hasSum.mul_left q) (hs .A).hasSum
    intro t
    simp only [series]
    split
    · rename_i h
      rw [mul_left_comm q]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ.1.le _)
      rw [← integral_const_mul q]
      apply integral_mono_ae ((hD.1 t h).2.1.const_mul q) (hi .A t h)
      filter_upwards [hj t h] with ω hw
      exact mul_le_mul_of_nonneg_right hw.1 ((hf t h _).1 c)
    · simp
  have hY : |gradSum M T γ c f .Y| ≤ L * gradSum M T γ c f .A := by
    rw [← Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm (hs .Y).norm).trans
    apply hasSum_le _ (hs .Y).norm.hasSum ((hs .A).hasSum.mul_left L)
    intro t
    simp only [series]
    split
    · rename_i h
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ.1.le _), mul_left_comm L]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ.1.le _)
      unfold s
      rw [← integral_const_mul L]
      apply norm_integral_le_of_norm_le ((hi .A t h).const_mul L)
      filter_upwards [hj t h] with ω hw
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hf t h _).1 c), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw.2 ((hf t h _).1 c)
    · simp
  have hpos := (mul_pos hq hF).trans_le hA
  rw [hid, ratio9, abs_div, abs_of_pos hpos]
  exact ⟨(le_div_iff₀ hF).mpr hA, (div_le_iff₀ hpos).mpr hY⟩

private lemma ratio_bound {M : Model} {T : ℕ∞} {γ c C : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    (h : ∀ G H, |VGH M T γ c f K G H| ≤ C) :
    |VRD M T γ c f K| ≤ C * (1 + |ratio9 M T γ c f|)^2 / dmu M T γ c f .A c ^ 2 := by
  rw [VRD, abs_div, abs_of_nonneg (sq_nonneg (dmu M T γ c f .A c))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (abs_sub _ _).trans
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_pow]
  refine (add_le_add (add_le_add (h .Y .Y) (mul_le_mul_of_nonneg_left (h .A .A)
    (sq_nonneg _))) (mul_le_mul_of_nonneg_left (h .Y .A) (by positivity))).trans_eq ?_
  ring

theorem solution :
    (∀ (Mb flo fhi : ℝ) (K : ℝ → ℝ), ∃ C : ℝ, ∀ (M : Model) (T : ℕ∞) (γ c : ℝ)
        (f : (t : ℕ) → PHist t → ℝ → ℝ),
        DiscountOK T γ → Assumption3 M T γ c f → Assumption4 M T γ c f →
        Assumptions56 M T γ c f K → 0 < Mb → 0 < flo → flo ≤ fhi →
        BoundedFutureMoments M T c Mb → DensityBoundsAt M T c f flo fhi →
        |VGH M T γ c f K .Y .Y| ≤ C * C2 γ T ∧ |VGH M T γ c f K .A .A| ≤ C * C2 γ T ∧
        |VGH M T γ c f K .Y .A| ≤ C * C2 γ T ∧
        |VRD M T γ c f K| ≤
          C * C2 γ T * (1 + |ratio9 M T γ c f|) ^ 2 / dmu M T γ c f .A c ^ 2) ∧
    (∀ (Mb flo fhi : ℝ) (K : ℝ → ℝ) (q L : ℝ), ∃ C : ℝ, ∀ (M : Model) (T : ℕ∞) (γ c : ℝ)
        (f : (t : ℕ) → PHist t → ℝ → ℝ),
        DiscountOK T γ → Assumption3 M T γ c f → Assumption4 M T γ c f →
        Assumptions56 M T γ c f K → 0 < Mb → 0 < flo → flo ≤ fhi →
        BoundedFutureMoments M T c Mb → DensityBoundsAt M T c f flo fhi →
        0 < q → JumpBounds M T γ c q L →
        |VRD M T γ c f K| ≤ C * C2 γ T) := by
  constructor
  · intro Mb flo fhi K
    refine ⟨constV Mb flo fhi K, ?_⟩
    intro M T γ c f hγ hf _ h56 hm hl hu hb hd
    have h := uniform_cov hγ hf.1 h56 hm hl hu hb hd
    exact ⟨h .Y .Y, h .A .A, h .Y .A, ratio_bound h⟩
  · intro Mb flo fhi K q L
    refine ⟨constV Mb flo fhi K * (1 + L)^2 / q^2, ?_⟩
    intro M T γ c f hγ hf _ h56 hm hl hu hb hd hq hj
    have h := uniform_cov hγ hf.1 h56 hm hl hu hb hd
    have hr := jump_control hγ hf.1 h56 hm hl hb hd hq hj
    have hn := (abs_nonneg _).trans (h .Y .Y)
    refine (ratio_bound h).trans ?_
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |ratio9 M T γ c f|)
      (add_le_add_right hr.2 1) 2
    refine (div_le_div₀ (mul_nonneg hn (sq_nonneg _)) (mul_le_mul_of_nonneg_left ht hn)
      (sq_pos_of_pos hq) (pow_le_pow_left₀ hq.le hr.1 _)).trans_eq ?_
    ring
