-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.early_exercise_premium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:35:36.339344+00:00
-- url     : https://prove2.me/submissions/d78b9e0d-039f-49a0-8d61-cc4f28700f06

import Theorems.hex_56.hex_f9.Thm_PeskirShiryaev_AmericanPut_U_sampling
import Theorems.hex_1d.hex_ef.Thm_PeskirShiryaev_AmericanPut_U_continuousOn
import Theorems.hex_3e.hex_b9.Thm_PeskirShiryaev_AmericanPut_U_differentiableAt
import Theorems.hex_8c.hex_f9.Thm_PeskirShiryaev_AmericanPut_exp_sampling
import Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic
import Theorems.hex_ff.hex_3f.Thm_PeskirShiryaev_AmericanPut_stopping_structure
import Theorems.hex_94.hex_d7.Thm_PeskirShiryaev_AmericanPut_optimal_entry
import Theorems.hex_d5.hex_05.Thm_PeskirShiryaev_AmericanPut_smooth_fit_right

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology
open scoped NNReal ENNReal

namespace PremAux

variable {Ω : Type*} [MeasurableSpace Ω]

theorem B_meas (M : Model Ω) (u : ℝ≥0) : Measurable[M.filtration u] (M.B u) := by
  intro s hs
  exact (le_iSup₂ (f := fun j (_ : j ≤ u) => MeasurableSpace.comap (M.B j) inferInstance) u le_rfl)
    _ ⟨s, hs, rfl⟩

theorem stock_measF (M : Model Ω) (x : ℝ) (u : ℝ≥0) : Measurable[M.filtration u] (M.stock x u) := by
  unfold Model.stock
  exact measurable_const.mul (((B_meas M u).const_mul _).add_const _).exp

theorem stock_cont (M : Model Ω) (x : ℝ) (ω : Ω) : Continuous (fun u : ℝ≥0 => M.stock x u ω) := by
  unfold Model.stock
  have := M.continuous ω
  fun_prop

theorem stock_meas (M : Model Ω) (x : ℝ) (s : ℝ≥0) : Measurable (M.stock x s) := by
  unfold Model.stock
  have := (M.measurable s).measurable
  fun_prop

theorem stopped_meas (M : Model Ω) (x : ℝ) (τ : Ω → ℝ≥0)
    (hτ : Measurable τ) : Measurable (fun ω => M.stock x (τ ω) ω) := by
  have hB : StronglyMeasurable (Function.uncurry M.B) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable M.continuous M.measurable
  have h1 : Measurable (fun ω => M.B (τ ω) ω) :=
    hB.measurable.comp (hτ.prodMk measurable_id)
  have h2 : Measurable (fun ω => ((τ ω : ℝ≥0) : ℝ)) := measurable_coe_nnreal_real.comp hτ
  unfold Model.stock
  fun_prop

theorem meas_of_opt (M : Model Ω) (τ : Ω → ℝ≥0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) : Measurable τ := by
  refine measurable_of_Iio fun s => ?_
  exact M.filtration.le s _ (hopt s)

noncomputable def hitPos (Z : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf (insert h {u | u ≤ h ∧ 0 < Z u ω})

section hit
variable (Z : ℝ≥0 → Ω → ℝ) (h : ℝ≥0)

theorem hitPos_le (ω : Ω) : hitPos Z h ω ≤ h :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _)

theorem hitPos_before (ω : Ω) (u : ℝ≥0) (hu : u < hitPos Z h ω) : Z u ω ≤ 0 := by
  by_contra hc
  push Not at hc
  have : hitPos Z h ω ≤ u :=
    csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ ⟨(hu.trans_le (hitPos_le Z h ω)).le, hc⟩)
  exact absurd hu (not_lt.2 this)

theorem hitPos_spec (hZc : ∀ ω, Continuous (fun u => Z u ω)) (ω : Ω) (hlt : hitPos Z h ω < h) :
    0 ≤ Z (hitPos Z h ω) ω := by
  set A := {u | u ≤ h ∧ 0 < Z u ω}
  have hne : A.Nonempty := by
    obtain ⟨b, hb, hbh⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (Set.insert_nonempty _ _)).1 hlt
    rcases hb with rfl | hb
    · exact absurd hbh (lt_irrefl _)
    · exact ⟨b, hb⟩
  have hmem := csInf_mem_closure hne (OrderBot.bddBelow A)
  have hsub : closure A ⊆ {u | 0 ≤ Z u ω} :=
    closure_minimal (fun u hu => hu.2.le) (isClosed_le continuous_const (hZc ω))
  have heq : hitPos Z h ω = h ⊓ sInf A := csInf_insert (OrderBot.bddBelow _) hne
  have : sInf A ≤ h := by
    obtain ⟨b, hb⟩ := hne
    exact (csInf_le (OrderBot.bddBelow _) hb).trans hb.1
  rw [heq, inf_eq_right.2 this]
  exact hsub hmem

theorem le_of_before_le (hZc : ∀ ω, Continuous (fun u => Z u ω)) (ω : Ω) (s : ℝ≥0) (hs : 0 < s)
    (hb : ∀ u < s, Z u ω ≤ 0) : Z s ω ≤ 0 := by
  have hsub : closure (Set.Iio s) ⊆ {u | Z u ω ≤ 0} :=
    closure_minimal (fun u hu => hb u hu) (isClosed_le (hZc ω) continuous_const)
  rw [closure_Iio' (a := s) ⟨0, hs⟩] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

theorem exists_rat_near (g : ℝ≥0 → ℝ) (hg : Continuous g) (y : ℝ≥0) (P : ℝ → Prop)
    (hP : ∀ᶠ v in nhds (g y), P v) :
    ∃ q : ℚ, ((q : ℝ).toNNReal ≤ y) ∧ P (g (q : ℝ).toNNReal) := by
  rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ y) with hy | hy
  · refine ⟨0, by simp, ?_⟩
    subst hy
    simpa using hP.self_of_nhds
  · have hev : ∀ᶠ u in nhds y, P (g u) := hg.continuousAt.eventually hP
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_self (y : ℝ) hε) (hy : (0:ℝ) < y))
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
    have hq1' : (y : ℝ) - ε < q := lt_of_le_of_lt (le_max_left _ _) hq1
    refine ⟨q, ?_, hball ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0.le]; exact hq2.le
    · rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0.le, abs_sub_lt_iff]
      constructor <;> linarith

theorem hitPos_optional (M : Model Ω) (hZc : ∀ ω, Continuous (fun u => Z u ω))
    (hZm : ∀ u, Measurable[M.filtration u] (Z u)) (s : ℝ≥0) :
    MeasurableSet[M.filtration s] {ω | hitPos Z h ω < s} := by
  have heq : {ω | hitPos Z h ω < s} = {_ω | h < s} ∪
      ⋃ q : ℚ, {ω | ((q : ℝ).toNNReal < s ∧ (q : ℝ).toNNReal ≤ h) ∧ 0 < Z (q : ℝ).toNNReal ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨b, hb, hbs⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (Set.insert_nonempty _ _)).1 hlt
      rcases hb with rfl | ⟨hbh, hbZ⟩
      · exact Or.inl hbs
      · right
        obtain ⟨q, hq, hqZ⟩ := exists_rat_near (fun u => Z u ω) (hZc ω) b (fun v => 0 < v)
          (lt_mem_nhds hbZ)
        exact ⟨q, ⟨hq.trans_lt hbs, hq.trans hbh⟩, hqZ⟩
    · rintro (h1 | ⟨q, ⟨hq1, hq2⟩, hq3⟩)
      · exact (hitPos_le Z h ω).trans_lt h1
      · exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _)
          (Set.mem_insert_of_mem _ ⟨hq2, hq3⟩)) hq1
  rw [heq]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun q => ?_)
  by_cases hc : ((q : ℝ).toNNReal < s ∧ (q : ℝ).toNNReal ≤ h)
  · simp only [hc, true_and]
    exact (M.filtration.mono hc.1.le) _ (measurableSet_lt measurable_const (hZm _))
  · simp only [hc, false_and, Set.ofPred_false, MeasurableSet.empty]

end hit

theorem B0 (M : Model Ω) : ∀ᵐ ω ∂M.P, M.B 0 ω = 0 :=
  M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero

theorem stock_zero (M : Model Ω) (x : ℝ) (ω : Ω) (h : M.B 0 ω = 0) : M.stock x 0 ω = x := by
  simp [Model.stock, h]

theorem stock_pos (M : Model Ω) {x : ℝ} (hx : 0 < x) (u : ℝ≥0) (ω : Ω) : 0 < M.stock x u ω :=
  mul_pos hx (Real.exp_pos _)

theorem U_T (M : Model Ω) (c : ℝ → ℝ) (y : ℝ) : M.U c M.T y = M.payoff y := by
  haveI := M.probability
  unfold Model.U
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
    add_zero, Real.toNNReal_zero]
  rw [integral_congr_ae (g := fun _ => M.payoff y) ?_]
  · simp
  filter_upwards [B0 M] with ω hω
  simp [stock_zero M y ω hω]

theorem exp_int (r a : ℝ) (hr : r ≠ 0) :
    ∫ u in (0:ℝ)..a, Real.exp (-r * u) = (1 - Real.exp (-r * a)) / r := by
  rw [intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) (neg_ne_zero.2 hr),
    integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem ii_congr (f g : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ v ∈ Set.Ioo 0 a, f v = g v) :
    ∫ u in (0:ℝ)..a, f u = ∫ u in (0:ℝ)..a, g u := by
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem toNN_lt {v : ℝ} (hv : 0 < v) {s : ℝ≥0} (h : v < s) : v.toNNReal < s :=
  (Real.toNNReal_lt_iff_lt_coe hv.le).2 h

theorem coe_toNN {v : ℝ} (hv : 0 < v) : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ hv.le

theorem opt_of_stop (M : Model Ω) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime M.filtration (fun ω => (τ ω : WithTop ℝ≥0))) (s : ℝ≥0) :
    MeasurableSet[M.filtration s] {ω | τ ω < s} := by
  have := hτ.measurableSet_lt s
  simpa only [WithTop.coe_lt_coe] using this

theorem tau_le {t T : ℝ} (ht : t ≤ T) {τ : ℝ≥0} (h : τ ≤ (T - t).toNNReal) : t + (τ : ℝ) ≤ T := by
  have : (τ : ℝ) ≤ T - t := by
    have := NNReal.coe_le_coe.2 h
    rwa [Real.coe_toNNReal _ (by linarith)] at this
  linarith

theorem exp_le_one' (M : Model Ω) (s : ℝ≥0) : Real.exp (-M.r * s) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [M.r_pos, s.2])

theorem comp_meas (M : Model Ω) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0))
    (t : ℝ) (ht : 0 ≤ t) (τ : Ω → ℝ≥0) (hτm : Measurable τ) (hτ : ∀ ω, t + (τ ω : ℝ) ≤ M.T)
    (Y : Ω → ℝ) (hY : Measurable Y) (hYp : ∀ ω, 0 < Y ω) :
    Measurable (fun ω => F (t + τ ω) (Y ω)) := by
  have hg : Measurable (fun ω => (⟨(t + (τ ω : ℝ), Y ω),
      ⟨⟨add_nonneg ht (τ ω).2, hτ ω⟩, hYp ω⟩⟩ : (Set.Icc 0 M.T ×ˢ Set.Ioi 0 : Set (ℝ × ℝ)))) :=
    ((measurable_const.add (measurable_coe_nnreal_real.comp hτm)).prodMk hY).subtype_mk
  exact hF.domRestrict.measurable.comp hg

theorem int_of_bdd (M : Model Ω) (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f M.P := by
  haveI := M.probability
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hC ω)

theorem U_bound (M : Model Ω) (c : ℝ → ℝ) (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) :
    0 ≤ M.U c t x ∧ M.U c t x ≤ M.K := by
  haveI := M.probability
  have hr := M.r_pos
  have hK := M.K_pos
  set h := M.T - t with hh
  have h0 : 0 ≤ h := by linarith [ht.2]
  set A := ∫ ω, M.payoff (M.stock x h.toNNReal ω) ∂M.P with hA
  set I := ∫ u in (0 : ℝ)..h, Real.exp (-M.r * u) *
      (M.P {ω | M.stock x u.toNNReal ω ≤ c (t + u)}).toReal with hI
  have hU : M.U c t x = Real.exp (-M.r * h) * A + M.r * M.K * I := rfl
  have hA0 : 0 ≤ A := integral_nonneg fun ω => le_max_right _ _
  have hAK : A ≤ M.K := by
    have := norm_integral_le_of_norm_le_const (μ := M.P) (C := M.K)
      (f := fun ω => M.payoff (M.stock x h.toNNReal ω)) (Eventually.of_forall fun ω => by
        have hp0 : 0 ≤ M.payoff (M.stock x h.toNNReal ω) := le_max_right _ _
        rw [Real.norm_eq_abs, abs_of_nonneg hp0]
        exact max_le (by linarith [stock_pos M hx h.toNNReal ω]) hK.le)
    simp only [probReal_univ, mul_one] at this
    exact (le_abs_self _).trans this
  have hp : ∀ u, 0 ≤ (M.P {ω | M.stock x u.toNNReal ω ≤ c (t + u)}).toReal ∧
      (M.P {ω | M.stock x u.toNNReal ω ≤ c (t + u)}).toReal ≤ 1 := by
    intro u
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg h0 fun u _ =>
    mul_nonneg (Real.exp_pos _).le (hp u).1
  have hIle : I ≤ (1 - Real.exp (-M.r * h)) / M.r := by
    have hE : 0 ≤ (1 - Real.exp (-M.r * h)) / M.r := by
      apply div_nonneg _ hr.le
      have : Real.exp (-M.r * h) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    by_cases hii : IntervalIntegrable (fun u => Real.exp (-M.r * u) *
        (M.P {ω | M.stock x u.toNNReal ω ≤ c (t + u)}).toReal) MeasureSpace.volume 0 h
    · rw [← exp_int M.r h hr.ne']
      refine intervalIntegral.integral_mono_on h0 hii
        (by apply Continuous.intervalIntegrable; fun_prop) fun u _ => ?_
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hp u).2
    · rw [hI, intervalIntegral.integral_undef hii]; exact hE
  have he1 : Real.exp (-M.r * h) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he0 := Real.exp_pos (-M.r * h)
  constructor
  · rw [hU]; positivity
  · rw [hU]
    have h1 : Real.exp (-M.r * h) * A ≤ Real.exp (-M.r * h) * M.K :=
      mul_le_mul_of_nonneg_left hAK he0.le
    have h2 : M.r * M.K * I ≤ M.r * M.K * ((1 - Real.exp (-M.r * h)) / M.r) :=
      mul_le_mul_of_nonneg_left hIle (by positivity)
    have h3 : M.r * M.K * ((1 - Real.exp (-M.r * h)) / M.r) = M.K * (1 - Real.exp (-M.r * h)) := by
      field_simp
    nlinarith

noncomputable def DD (M : Model Ω) (t x : ℝ) : ℝ := M.U M.boundary t x - M.value t x

theorem hb_meas (M : Model Ω) : Measurable M.boundary := (stopping_structure M).1.measurable

theorem hb_cnt (M : Model Ω) : Set.Countable {s | ¬ ContinuousAt M.boundary s} :=
  (stopping_structure M).1.countable_not_continuousAt

theorem V_cont (M : Model Ω) :
    ContinuousOn (fun p : ℝ × ℝ => M.value p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) :=
  (value_basic M).2.2.2.2.2.2.1

theorem U_cont (M : Model Ω) :
    ContinuousOn (fun p : ℝ × ℝ => M.U M.boundary p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) :=
  U_continuousOn M M.boundary (hb_meas M) (hb_cnt M)

theorem D_cont (M : Model Ω) :
    ContinuousOn (fun p : ℝ × ℝ => DD M p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) :=
  (U_cont M).sub (V_cont M)

theorem D_T (M : Model Ω) (y : ℝ) (hy : 0 < y) : DD M M.T y = 0 := by
  unfold DD
  rw [U_T, (value_basic M).2.2.1 M.T y le_rfl hy, sub_self]

theorem V_bound (M : Model Ω) (t x : ℝ) (hx : 0 < x) : 0 ≤ M.value t x ∧ M.value t x ≤ M.K :=
  ⟨(le_max_right _ _).trans ((value_basic M).1 t x hx), (value_basic M).2.1 t x hx⟩

theorem D_bound (M : Model Ω) (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) :
    |DD M t x| ≤ M.K := by
  have h1 := U_bound M M.boundary t x ht hx
  have h2 := V_bound M t x hx
  unfold DD
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem V_S (M : Model Ω) (s y : ℝ) (hs : s ∈ Set.Ico 0 M.T) (hy : 0 < y) (hyb : y ≤ M.boundary s) :
    M.value s y = M.K - y := by
  have hSS := stopping_structure M
  have hbK := (hSS.2.2.1 s hs).2
  rw [(hSS.2.2.2.1 s hs y hy).2 hyb, Model.payoff, max_eq_left (by linarith)]

theorem V_ge (M : Model Ω) (s y : ℝ) (hy : 0 < y) : M.K - y ≤ M.value s y :=
  (le_max_left _ _).trans ((value_basic M).1 s y hy)

theorem C_id (M : Model Ω) (t x : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x)
    (hxb : M.boundary t < x) :
    ∃ g : Ω → ℝ, Integrable g M.P ∧ DD M t x = ∫ ω, g ω ∂M.P ∧
      ∀ ω, g ω = 0 ∨ ∃ s y w, s ∈ Set.Ico t M.T ∧ 0 < y ∧ y ≤ M.boundary s ∧
        0 ≤ w ∧ w ≤ 1 ∧ g ω = w * DD M s y := by
  haveI := M.probability
  have hSS := stopping_structure M
  have htT : t ≤ M.T := ht.2.le
  obtain ⟨τ, hadm, hrew, hst⟩ := optimal_entry M t x ⟨ht.1, htT⟩ hx
  have hopt := opt_of_stop M τ hadm.1
  have hτm := meas_of_opt M τ hopt
  have hτT : ∀ ω, t + (τ ω : ℝ) ≤ M.T := fun ω => tau_le htT (hadm.2 ω)
  have hsamp := U_sampling M M.boundary (hb_meas M) (hb_cnt M) t x ⟨ht.1, htT⟩ hx τ hadm.2 hopt
  have hinner : ∀ ω, (∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t + v)} (fun _ => (1 : ℝ)) u)
        = 0 := by
    intro ω
    have hz : (∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t + v)} (fun _ => (1 : ℝ)) u) =
        ∫ u in (0 : ℝ)..(τ ω : ℝ), (0:ℝ) := ?_
    · rw [hz, intervalIntegral.integral_zero]
    refine ii_congr _ _ _ (τ ω).2 fun v hv => ?_
    have hlt : v.toNNReal < τ ω := toNN_lt hv.1 hv.2
    have hC := (hst ω).2 _ hlt
    rw [coe_toNN hv.1] at hC
    have hmem : t + v ∈ Set.Ico 0 M.T := ⟨by linarith [ht.1, hv.1], by linarith [hv.2, hτT ω]⟩
    have hnot : ¬ M.stock x v.toNNReal ω ≤ M.boundary (t + v) := by
      intro hle
      have := (hSS.2.2.2.1 _ hmem _ (stock_pos M hx _ ω)).2 hle
      linarith
    rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t + v)}
      from hnot), mul_zero]
  simp_rw [hinner, mul_zero, add_zero] at hsamp
  have hV : M.value t x = ∫ ω, Real.exp (-M.r * τ ω) *
      M.value (t + τ ω) (M.stock x (τ ω) ω) ∂M.P := by
    rw [← hrew]; unfold Model.reward
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [(hst ω).1]
  have hXm := stopped_meas M x τ hτm
  have hEm : Measurable (fun ω => Real.exp (-M.r * τ ω)) := by
    have := measurable_coe_nnreal_real.comp hτm
    exact (this.const_mul _).exp
  have hUm := comp_meas M (M.U M.boundary) (U_cont M) t ht.1 τ hτm hτT _ hXm
    (fun ω => stock_pos M hx _ ω)
  have hVm := comp_meas M M.value (V_cont M) t ht.1 τ hτm hτT _ hXm
    (fun ω => stock_pos M hx _ ω)
  have hmem : ∀ ω, t + (τ ω : ℝ) ∈ Set.Icc 0 M.T := fun ω =>
    ⟨add_nonneg ht.1 (τ ω).2, hτT ω⟩
  have hUi : Integrable (fun ω => Real.exp (-M.r * τ ω) *
      M.U M.boundary (t + τ ω) (M.stock x (τ ω) ω)) M.P := by
    refine int_of_bdd M _ (hEm.mul hUm) M.K fun ω => ?_
    have hb := U_bound M M.boundary _ (M.stock x (τ ω) ω) (hmem ω) (stock_pos M hx (τ ω) ω)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hb.1]
    calc _ ≤ 1 * M.K := mul_le_mul (exp_le_one' M _) hb.2 hb.1 zero_le_one
      _ = M.K := one_mul _
  have hVi : Integrable (fun ω => Real.exp (-M.r * τ ω) *
      M.value (t + τ ω) (M.stock x (τ ω) ω)) M.P := by
    refine int_of_bdd M _ (hEm.mul hVm) M.K fun ω => ?_
    have hb := V_bound M (t + τ ω) (M.stock x (τ ω) ω) (stock_pos M hx (τ ω) ω)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hb.1]
    calc _ ≤ 1 * M.K := mul_le_mul (exp_le_one' M _) hb.2 hb.1 zero_le_one
      _ = M.K := one_mul _
  refine ⟨fun ω => Real.exp (-M.r * τ ω) * DD M (t + τ ω) (M.stock x (τ ω) ω), ?_, ?_, ?_⟩
  · refine (hUi.sub hVi).congr (Eventually.of_forall fun ω => ?_)
    simp only [DD, mul_sub, Pi.sub_apply]
  · unfold DD
    rw [hsamp, hV, ← integral_sub hUi hVi]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [DD, mul_sub]
  · intro ω
    rcases lt_or_eq_of_le (hτT ω) with hlt | heq
    · right
      have hm : t + (τ ω : ℝ) ∈ Set.Ico 0 M.T := ⟨(hmem ω).1, hlt⟩
      refine ⟨t + τ ω, M.stock x (τ ω) ω, Real.exp (-M.r * τ ω),
        ⟨by linarith [(τ ω).2], hlt⟩, stock_pos M hx _ ω,
        (hSS.2.2.2.1 _ hm _ (stock_pos M hx _ ω)).1 (hst ω).1, (Real.exp_pos _).le,
        exp_le_one' M _, rfl⟩
    · left
      simp only [heq, D_T M _ (stock_pos M hx _ ω), mul_zero]

theorem C_up (M : Model Ω) (t x : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x)
    (hxb : M.boundary t < x) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ s y, s ∈ Set.Ico t M.T → 0 < y → y ≤ M.boundary s → DD M s y ≤ C) :
    DD M t x ≤ C := by
  haveI := M.probability
  obtain ⟨g, hgi, hD, hg⟩ := C_id M t x ht hx hxb
  rw [hD]
  calc ∫ ω, g ω ∂M.P ≤ ∫ _ω, C ∂M.P := integral_mono hgi (integrable_const _) fun ω => by
        rcases hg ω with h0 | ⟨s, y, w, hs, hy, hyb, hw0, hw1, hgw⟩
        · simp only [h0]; exact hC0
        · rw [hgw]
          have := hC s y hs hy hyb
          nlinarith
    _ = C := by simp

theorem C_low (M : Model Ω) (t x : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x)
    (hxb : M.boundary t < x) (C : ℝ) (hC0 : C ≤ 0)
    (hC : ∀ s y, s ∈ Set.Ico t M.T → 0 < y → y ≤ M.boundary s → C ≤ DD M s y) :
    C ≤ DD M t x := by
  haveI := M.probability
  obtain ⟨g, hgi, hD, hg⟩ := C_id M t x ht hx hxb
  rw [hD]
  calc C = ∫ _ω, C ∂M.P := by simp
    _ ≤ ∫ ω, g ω ∂M.P := integral_mono (integrable_const _) hgi fun ω => by
        rcases hg ω with h0 | ⟨s, y, w, hs, hy, hyb, hw0, hw1, hgw⟩
        · simp only [h0]; exact hC0
        · simp only
          rw [hgw]
          have := hC s y hs hy hyb
          nlinarith

theorem S_id (M : Model Ω) (t x L : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x) (hxL : x < L)
    (hLb : L ≤ M.boundary t) :
    ∃ g w : Ω → ℝ, Integrable g M.P ∧ Integrable w M.P ∧ DD M t x = ∫ ω, g ω ∂M.P ∧
      L * ∫ ω, w ω ∂M.P ≤ x ∧
      ∀ ω, 0 ≤ w ω ∧ ∃ s ∈ Set.Ico t M.T, g ω = w ω * DD M s L := by
  haveI := M.probability
  have hSS := stopping_structure M
  have htT : t ≤ M.T := ht.2.le
  have hL0 : 0 < L := hx.trans hxL
  have hbK : M.boundary t < M.K := (hSS.2.2.1 t ht).2
  set h : ℝ≥0 := (M.T - t).toNNReal with hh
  have hhT : (h : ℝ) = M.T - t := Real.coe_toNNReal _ (by linarith [ht.2])
  have hhpos : 0 < h := by rw [← NNReal.coe_pos, hhT]; linarith [ht.2]
  set Z : ℝ≥0 → Ω → ℝ := fun u ω => M.stock x u ω - L with hZ
  have hZc : ∀ ω, Continuous (fun u => Z u ω) := fun ω => (stock_cont M x ω).sub continuous_const
  have hZm : ∀ u, Measurable[M.filtration u] (Z u) := fun u =>
    (stock_measF M x u).sub measurable_const
  set σ := hitPos Z h with hσ
  have hσh := hitPos_le Z h
  have hopt := hitPos_optional Z h M hZc hZm
  have hσm := meas_of_opt M σ hopt
  have hσT : ∀ ω, t + (σ ω : ℝ) ≤ M.T := fun ω => tau_le htT (hσh ω)
  have hsamp := U_sampling M M.boundary (hb_meas M) (hb_cnt M) t x ⟨ht.1, htT⟩ hx σ hσh hopt
  have hr : M.r ≠ 0 := M.r_pos.ne'
  have hinner : ∀ ω, (∫ u in (0 : ℝ)..(σ ω : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t + v)} (fun _ => (1 : ℝ)) u) =
      (1 - Real.exp (-M.r * σ ω)) / M.r := by
    intro ω
    rw [← exp_int M.r (σ ω) hr]
    refine ii_congr _ _ _ (σ ω).2 fun v hv => ?_
    have hle : Z v.toNNReal ω ≤ 0 := hitPos_before Z h ω _ (toNN_lt hv.1 hv.2)
    simp only [hZ] at hle
    have hbm : M.boundary t ≤ M.boundary (t + v) := (hSS.1) (by linarith [hv.1])
    rw [Set.indicator_of_mem (show v ∈ {v : ℝ | M.stock x v.toNNReal ω ≤ M.boundary (t + v)} by
      simp only [Set.mem_setOf_eq]; linarith), mul_one]
  simp_rw [hinner] at hsamp
  have hW := exp_sampling M x h σ hσh hopt
  have hWi : Integrable (fun ω => Real.exp (-M.r * σ ω) * M.stock x (σ ω) ω) M.P :=
    Integrable.of_integral_ne_zero (by rw [hW]; exact hx.ne')
  have hXm := stopped_meas M x σ hσm
  have hEm : Measurable (fun ω => Real.exp (-M.r * σ ω)) := by
    have := measurable_coe_nnreal_real.comp hσm
    exact (this.const_mul _).exp
  have hEi : Integrable (fun ω => Real.exp (-M.r * σ ω)) M.P := by
    refine int_of_bdd M _ hEm 1 fun ω => ?_
    rw [abs_of_pos (Real.exp_pos _)]; exact exp_le_one' M _
  have hmem : ∀ ω, t + (σ ω : ℝ) ∈ Set.Icc 0 M.T := fun ω =>
    ⟨add_nonneg ht.1 (σ ω).2, hσT ω⟩
  have hUm := comp_meas M (M.U M.boundary) (U_cont M) t ht.1 σ hσm hσT _ hXm
    (fun ω => stock_pos M hx _ ω)
  have hUi : Integrable (fun ω => Real.exp (-M.r * σ ω) *
      M.U M.boundary (t + σ ω) (M.stock x (σ ω) ω)) M.P := by
    refine int_of_bdd M _ (hEm.mul hUm) M.K fun ω => ?_
    have hb := U_bound M M.boundary _ (M.stock x (σ ω) ω) (hmem ω) (stock_pos M hx (σ ω) ω)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hb.1]
    calc _ ≤ 1 * M.K := mul_le_mul (exp_le_one' M _) hb.2 hb.1 zero_le_one
      _ = M.K := one_mul _

  have hXle : ∀ ω, M.B 0 ω = 0 → M.stock x (σ ω) ω ≤ L := by
    intro ω hω0
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ σ ω) with h0 | h0
    · rw [← h0, stock_zero M x ω hω0]; exact hxL.le
    · have := le_of_before_le Z hZc ω _ h0 (hitPos_before Z h ω)
      simp only [hZ] at this; linarith
  have hXeq : ∀ ω, M.B 0 ω = 0 → σ ω < h → M.stock x (σ ω) ω = L := by
    intro ω hω0 hlt
    have h1 := hitPos_spec Z h hZc ω hlt
    simp only [hZ] at h1
    linarith [hXle ω hω0]

  set w : Ω → ℝ := fun ω => if σ ω < h then Real.exp (-M.r * σ ω) else 0 with hw
  set g : Ω → ℝ := fun ω => if σ ω < h then Real.exp (-M.r * σ ω) * DD M (t + σ ω) L else 0
    with hg
  have hDLm := comp_meas M (DD M) (D_cont M) t ht.1 σ hσm hσT (fun _ => L) measurable_const
    (fun _ => hL0)
  have hlt_meas : MeasurableSet {ω | σ ω < h} := measurableSet_lt hσm measurable_const
  have hwm : Measurable w := Measurable.ite hlt_meas hEm measurable_const
  have hgm : Measurable g := Measurable.ite hlt_meas (hEm.mul hDLm) measurable_const
  have hwi : Integrable w M.P := by
    refine int_of_bdd M _ hwm 1 fun ω => ?_
    simp only [hw]
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]; exact exp_le_one' M _
    · simp
  have hgi : Integrable g M.P := by
    refine int_of_bdd M _ hgm M.K fun ω => ?_
    simp only [hg]
    split_ifs
    · have hb := D_bound M _ L (hmem ω) hL0
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ 1 * M.K := mul_le_mul (exp_le_one' M _) hb (abs_nonneg _) zero_le_one
        _ = M.K := one_mul _
    · simp [M.K_pos.le]
  refine ⟨g, w, hgi, hwi, ?_, ?_, ?_⟩
  ·
    have hVx : M.value t x = M.K - x := V_S M t x ht hx (hxL.le.trans hLb)
    have hKE : Integrable (fun ω => M.K - M.K * Real.exp (-M.r * σ ω)) M.P :=
      (integrable_const _).sub (hEi.const_mul _)
    have hAKE : Integrable (fun ω => Real.exp (-M.r * σ ω) *
        M.U M.boundary (t + σ ω) (M.stock x (σ ω) ω) - M.K * Real.exp (-M.r * σ ω)) M.P :=
      hUi.sub (hEi.const_mul _)
    have e1 : M.U M.boundary t x = ∫ ω, (Real.exp (-M.r * σ ω) *
        M.U M.boundary (t + σ ω) (M.stock x (σ ω) ω)) ∂M.P +
        ∫ ω, (M.K - M.K * Real.exp (-M.r * σ ω)) ∂M.P := by
      rw [hsamp, ← integral_add hUi hKE]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      congr 1
      field_simp
    have e1' : ∫ ω, (M.K - M.K * Real.exp (-M.r * σ ω)) ∂M.P =
        M.K - M.K * ∫ ω, Real.exp (-M.r * σ ω) ∂M.P := by
      rw [integral_sub (integrable_const _) (hEi.const_mul _), integral_const_mul]
      simp
    have e3 : ∫ ω, g ω ∂M.P = ∫ ω, (Real.exp (-M.r * σ ω) *
        M.U M.boundary (t + σ ω) (M.stock x (σ ω) ω) - M.K * Real.exp (-M.r * σ ω)
        + Real.exp (-M.r * σ ω) * M.stock x (σ ω) ω) ∂M.P := by
      refine integral_congr_ae ?_
      filter_upwards [B0 M] with ω hω0
      simp only [hg]
      split_ifs with hlt
      · rw [hXeq ω hω0 hlt]
        have hm : t + (σ ω : ℝ) ∈ Set.Ico 0 M.T := ⟨(hmem ω).1, by
          have : (σ ω : ℝ) < h := hlt
          linarith⟩
        have hLb' : L ≤ M.boundary (t + σ ω) := hLb.trans (hSS.1 (by linarith [(σ ω).2]))
        unfold DD
        rw [V_S M _ L hm hL0 hLb']
        ring
      · have heq : σ ω = h := le_antisymm (hσh ω) (not_lt.1 hlt)
        have htT' : t + (σ ω : ℝ) = M.T := by rw [heq, hhT]; ring
        rw [htT', U_T, Model.payoff, max_eq_left (by linarith [hXle ω hω0])]
        ring
    rw [e3, integral_add hAKE hWi, integral_sub hUi (hEi.const_mul _),
      integral_const_mul, hW]
    unfold DD
    rw [e1, e1', hVx]
    ring
  ·
    rw [← integral_const_mul, ← hW]
    refine integral_mono_ae (hwi.const_mul _) hWi ?_
    filter_upwards [B0 M] with ω hω0
    simp only [hw]
    split_ifs with hlt
    · rw [hXeq ω hω0 hlt]; ring_nf; rfl
    · rw [mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (stock_pos M hx _ ω).le
  · intro ω
    simp only [hw, hg]
    split_ifs with hlt
    · refine ⟨(Real.exp_pos _).le, t + σ ω, ⟨by linarith [(σ ω).2], ?_⟩, rfl⟩
      have : (σ ω : ℝ) < h := hlt
      linarith
    · exact ⟨le_rfl, t, ⟨le_rfl, ht.2⟩, by ring⟩

theorem S_up (M : Model Ω) (t x L : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x) (hxL : x < L)
    (hLb : L ≤ M.boundary t) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ s ∈ Set.Ico t M.T, DD M s L ≤ C) :
    DD M t x ≤ C * x / L := by
  obtain ⟨g, w, hgi, hwi, hD, hmass, hgw⟩ := S_id M t x L ht hx hxL hLb
  have hL0 : 0 < L := hx.trans hxL
  rw [hD]
  calc ∫ ω, g ω ∂M.P ≤ ∫ ω, C * w ω ∂M.P := integral_mono hgi (hwi.const_mul _) fun ω => by
        obtain ⟨hw0, s, hs, hg⟩ := hgw ω
        rw [hg]
        have := hC s hs
        nlinarith
    _ = C * ∫ ω, w ω ∂M.P := integral_const_mul _ _
    _ ≤ C * x / L := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hC0
        rw [le_div_iff₀ hL0]; linarith

theorem S_low (M : Model Ω) (t x L : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x) (hxL : x < L)
    (hLb : L ≤ M.boundary t) (C : ℝ) (hC0 : C ≤ 0) (hC : ∀ s ∈ Set.Ico t M.T, C ≤ DD M s L) :
    C * x / L ≤ DD M t x := by
  obtain ⟨g, w, hgi, hwi, hD, hmass, hgw⟩ := S_id M t x L ht hx hxL hLb
  have hL0 : 0 < L := hx.trans hxL
  rw [hD]
  have hw0 : 0 ≤ ∫ ω, w ω ∂M.P := integral_nonneg fun ω => (hgw ω).1
  calc C * x / L ≤ C * ∫ ω, w ω ∂M.P := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonpos_left _ hC0
        rw [le_div_iff₀ hL0]; linarith
    _ = ∫ ω, C * w ω ∂M.P := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, g ω ∂M.P := integral_mono (hwi.const_mul _) hgi fun ω => by
        obtain ⟨hw0, s, hs, hg⟩ := hgw ω
        rw [hg]
        have := hC s hs
        nlinarith

theorem b_pos (M : Model Ω) (t0 : ℝ) (ht0 : t0 ∈ Set.Ioo 0 M.T) : 0 < M.boundary t0 := by
  haveI := M.probability
  have hSS := stopping_structure M
  by_contra hcon
  push Not at hcon
  have hK := M.K_pos
  have hr := M.r_pos
  set e := Real.exp (-M.r * t0) with he
  have he1 : e < 1 := Real.exp_lt_one_iff.2 (by nlinarith [ht0.1])
  have he0 : 0 < e := Real.exp_pos _
  set x := M.K * (1 - e) / 2 with hxdef
  have hx : 0 < x := by rw [hxdef]; apply div_pos _ two_pos; nlinarith
  have hxK : x < M.K := by rw [hxdef]; nlinarith
  obtain ⟨τ, hadm, hrew, hst⟩ := optimal_entry M 0 x ⟨le_rfl, M.T_pos.le⟩ hx
  have hτ : ∀ ω, t0 < (τ ω : ℝ) := by
    intro ω
    by_contra hle
    push Not at hle
    have hm : (0:ℝ) + τ ω ∈ Set.Ico 0 M.T := ⟨by simp, by simp; linarith [ht0.2]⟩
    have h1 := (hSS.2.2.2.1 _ hm _ (stock_pos M hx _ ω)).1 (hst ω).1
    have h2 : M.boundary (0 + τ ω) ≤ M.boundary t0 := hSS.1 (by simp; exact hle)
    linarith [stock_pos M hx (τ ω) ω]
  have hbnd : M.reward x τ ≤ e * M.K := by
    have := norm_integral_le_of_norm_le_const (μ := M.P) (C := e * M.K)
      (f := fun ω => Real.exp (-M.r * (τ ω : ℝ)) * M.payoff (M.stock x (τ ω) ω))
      (Eventually.of_forall fun ω => by
        have hp0 : 0 ≤ M.payoff (M.stock x (τ ω) ω) := le_max_right _ _
        have hpK : M.payoff (M.stock x (τ ω) ω) ≤ M.K :=
          max_le (by linarith [stock_pos M hx (τ ω) ω]) hK.le
        have hee : Real.exp (-M.r * (τ ω : ℝ)) ≤ e :=
          Real.exp_le_exp.2 (by nlinarith [hτ ω])
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp0)]
        exact mul_le_mul hee hpK hp0 he0.le)
    simp only [probReal_univ, mul_one] at this
    exact (le_abs_self _).trans (by simpa [Model.reward] using this)
  have hV := V_ge M 0 x hx
  rw [← hrew] at hV
  have : M.K - x > e * M.K := by rw [hxdef]; nlinarith
  linarith

def Sp (b : ℝ → ℝ) (t0 T : ℝ) : Set (ℝ × ℝ) := {p | t0 ≤ p.1 ∧ p.1 < T ∧ 0 < p.2 ∧ p.2 ≤ b p.1}

theorem attain (T t0 K L0 : ℝ) (b : ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (hb : Monotone b) (hbr : ∀ s ∈ Set.Icc t0 T, ContinuousWithinAt b (Set.Ici s) s)
    (hbK : ∀ s ∈ Set.Icc t0 T, b s ≤ K) (hL0 : 0 < L0)
    (hE : ContinuousOn (fun p : ℝ × ℝ => E p.1 p.2) (Set.Icc t0 T ×ˢ Set.Ioi 0))
    (hET : ∀ y, 0 < y → E T y = 0)
    (hbdd : BddAbove ((fun p : ℝ × ℝ => E p.1 p.2) '' Sp b t0 T))
    (hpos : 0 < sSup ((fun p : ℝ × ℝ => E p.1 p.2) '' Sp b t0 T))
    (hsmall : ∀ p ∈ Sp b t0 T, p.2 < L0 →
      E p.1 p.2 ≤ sSup ((fun p : ℝ × ℝ => E p.1 p.2) '' Sp b t0 T) * p.2 / L0) :
    ∃ p ∈ Sp b t0 T, E p.1 p.2 = sSup ((fun p : ℝ × ℝ => E p.1 p.2) '' Sp b t0 T) := by
  set S := Sp b t0 T with hS
  set f := fun p : ℝ × ℝ => E p.1 p.2 with hf
  set Mx := sSup (f '' S) with hMx
  have hne : (f '' S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : Mx = 0 := by rw [hMx, hemp, Real.sSup_empty]
    linarith
  set Q := {p : ℝ × ℝ | p ∈ Set.Icc t0 T ×ˢ Set.Icc (L0 / 2) K ∧ p.2 ≤ b p.1} with hQ
  have hinQ : ∀ p ∈ S, Mx / 2 < f p → p ∈ Q := by
    intro p hp hfp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hy : L0 / 2 ≤ p.2 := by
      by_contra hlt
      push Not at hlt
      have := hsmall p ⟨h1, h2, h3, h4⟩ (by linarith)
      have : Mx * p.2 / L0 ≤ Mx / 2 := by
        rw [div_le_iff₀ hL0]
        nlinarith
      simp only [hf] at hfp
      linarith
    exact ⟨⟨⟨h1, h2.le⟩, hy, h4.trans (hbK _ ⟨h1, h2.le⟩)⟩, h4⟩
  have hQsub : Q ⊆ Set.Icc t0 T ×ˢ Set.Ioi 0 := fun p hp =>
    ⟨hp.1.1, lt_of_lt_of_le (half_pos hL0) hp.1.2.1⟩
  have hQcl : IsClosed Q := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have hp1 : p ∈ Set.Icc t0 T ×ˢ Set.Icc (L0 / 2) K :=
      (isClosed_Icc.prod isClosed_Icc).closure_subset (closure_mono (fun q hq => hq.1) hp)
    refine ⟨hp1, ?_⟩
    by_contra hlt
    push Not at hlt
    set m := (b p.1 + p.2) / 2 with hm
    have hev : ∀ᶠ s in 𝓝[≥] p.1, b s < m :=
      (hbr p.1 hp1.1).eventually (gt_mem_nhds (by rw [hm]; linarith))
    obtain ⟨c, hc, hcsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    have hW : Set.Iio c ×ˢ Set.Ioi m ∈ 𝓝 p :=
      prod_mem_nhds (Iio_mem_nhds hc) (Ioi_mem_nhds (by rw [hm]; linarith))
    obtain ⟨q, hqW, hqQ⟩ := mem_closure_iff_nhds.1 hp _ hW
    have hq2 : m < q.2 := hqW.2
    have hq1 : q.1 < c := hqW.1
    have hqb := hqQ.2
    rcases le_or_gt p.1 q.1 with hle | hgt
    · have := hcsub ⟨hle, hq1⟩
      simp only [Set.mem_setOf_eq] at this
      linarith
    · have := hb hgt.le
      linarith
  have hQc : IsCompact Q :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hQcl (fun p hp => hp.1)
  obtain ⟨_, ⟨p0, hp0S, rfl⟩, hp0⟩ := exists_lt_of_lt_csSup hne (half_lt_self hpos)
  obtain ⟨ps, hpsQ, hmax⟩ := hQc.exists_isMaxOn ⟨p0, hinQ p0 hp0S hp0⟩ (hE.mono hQsub)
  have hge : Mx ≤ f ps := by
    have : Mx ≤ max (f ps) (Mx / 2) := by
      refine csSup_le hne ?_
      rintro _ ⟨p, hpS, rfl⟩
      by_cases h : Mx / 2 < f p
      · exact le_max_of_le_left (hmax (hinQ p hpS h))
      · exact le_max_of_le_right (not_lt.1 h)
    rcases le_max_iff.1 this with h | h
    · exact h
    · linarith
  have hps2 : 0 < ps.2 := (hQsub hpsQ).2
  have hps1 : ps.1 < T := by
    rcases lt_or_eq_of_le hpsQ.1.1.2 with h | h
    · exact h
    · exfalso
      have : f ps = 0 := by simp only [hf]; rw [h]; exact hET _ hps2
      linarith
  have hpsS : ps ∈ S := ⟨hpsQ.1.1.1, hps1, hps2, hpsQ.2⟩
  exact ⟨ps, hpsS, le_antisymm (le_csSup hbdd ⟨ps, hpsS, rfl⟩) hge⟩

theorem D_bddAbove (M : Model Ω) (t0 : ℝ) (ht0 : 0 ≤ t0) :
    BddAbove ((fun p : ℝ × ℝ => DD M p.1 p.2) '' Sp M.boundary t0 M.T) := by
  refine ⟨M.K, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans (D_bound M p.1 p.2 ⟨ht0.trans hp.1, hp.2.1.le⟩ hp.2.2.1)

theorem negD_bddAbove (M : Model Ω) (t0 : ℝ) (ht0 : 0 ≤ t0) :
    BddAbove ((fun p : ℝ × ℝ => -DD M p.1 p.2) '' Sp M.boundary t0 M.T) := by
  refine ⟨M.K, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (neg_le_abs _).trans (D_bound M p.1 p.2 ⟨ht0.trans hp.1, hp.2.1.le⟩ hp.2.2.1)

theorem glob_up (M : Model Ω) (t0 : ℝ) (ht0 : 0 ≤ t0) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ Sp M.boundary t0 M.T, DD M p.1 p.2 ≤ C) :
    ∀ t ∈ Set.Icc t0 M.T, ∀ x, 0 < x → DD M t x ≤ C := by
  intro t ht x hx
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · have ht' : t ∈ Set.Ico 0 M.T := ⟨ht0.trans ht.1, hlt⟩
    rcases le_or_gt x (M.boundary t) with hxb | hxb
    · exact hC (t, x) ⟨ht.1, hlt, hx, hxb⟩
    · exact C_up M t x ht' hx hxb C hC0 fun s y hs hy hyb =>
        hC (s, y) ⟨ht.1.trans hs.1, hs.2, hy, hyb⟩
  · rw [heq, D_T M x hx]; exact hC0

theorem glob_low (M : Model Ω) (t0 : ℝ) (ht0 : 0 ≤ t0) (C : ℝ) (hC0 : C ≤ 0)
    (hC : ∀ p ∈ Sp M.boundary t0 M.T, C ≤ DD M p.1 p.2) :
    ∀ t ∈ Set.Icc t0 M.T, ∀ x, 0 < x → C ≤ DD M t x := by
  intro t ht x hx
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · have ht' : t ∈ Set.Ico 0 M.T := ⟨ht0.trans ht.1, hlt⟩
    rcases le_or_gt x (M.boundary t) with hxb | hxb
    · exact hC (t, x) ⟨ht.1, hlt, hx, hxb⟩
    · exact C_low M t x ht' hx hxb C hC0 fun s y hs hy hyb =>
        hC (s, y) ⟨ht.1.trans hs.1, hs.2, hy, hyb⟩
  · rw [heq, D_T M x hx]; exact hC0

theorem neg_tendsto : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[<] 0) := by
  simpa using (tendsto_neg_nhdsGT_neg (a := (0:ℝ)))

theorem second_diff_tendsto (u : ℝ → ℝ) (β : ℝ) (hu : DifferentiableAt ℝ u β) :
    Tendsto (fun ε : ℝ => (u (β + ε) + u (β - ε) - 2 * u β) / ε) (𝓝[>] 0) (𝓝 0) := by
  have hd := hu.hasDerivAt
  have h1 := hd.tendsto_slope_zero_right
  have h2 := hd.tendsto_slope_zero_left.comp neg_tendsto
  have h3 := h1.sub h2
  rw [sub_self] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε
  simp only [Function.comp, smul_eq_mul, ← sub_eq_add_neg]
  field_simp
  ring

theorem max_part (M : Model Ω) (t0 : ℝ) (ht0 : t0 ∈ Set.Ioo 0 M.T) :
    sSup ((fun p : ℝ × ℝ => DD M p.1 p.2) '' Sp M.boundary t0 M.T) ≤ 0 := by
  have hSS := stopping_structure M
  set Mx := sSup ((fun p : ℝ × ℝ => DD M p.1 p.2) '' Sp M.boundary t0 M.T) with hMx
  by_contra hpos
  push Not at hpos
  have ht00 : 0 ≤ t0 := ht0.1.le
  set L0 := M.boundary t0 with hL0def
  have hL0 : 0 < L0 := b_pos M t0 ht0
  have hbdd := D_bddAbove M t0 ht00
  have hle : ∀ p ∈ Sp M.boundary t0 M.T, DD M p.1 p.2 ≤ Mx := fun p hp =>
    le_csSup hbdd ⟨p, hp, rfl⟩
  have hglob := glob_up M t0 ht00 Mx hpos.le hle
  have hbK : ∀ s ∈ Set.Icc t0 M.T, M.boundary s ≤ M.K := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with h | h
    · exact (hSS.2.2.1 s ⟨ht00.trans hs.1, h⟩).2.le
    · rw [h, hSS.2.1]
  have hsmall : ∀ p ∈ Sp M.boundary t0 M.T, p.2 < L0 → DD M p.1 p.2 ≤ Mx * p.2 / L0 := by
    intro p hp hpL
    exact S_up M p.1 p.2 L0 ⟨ht00.trans hp.1, hp.2.1⟩ hp.2.2.1 hpL (hSS.1 hp.1) Mx hpos.le
      fun s hs => hle (s, L0) ⟨hp.1.trans hs.1, hs.2, hL0, hSS.1 (hp.1.trans hs.1)⟩
  obtain ⟨ps, hps, hpsD⟩ := attain M.T t0 M.K L0 M.boundary (DD M) hSS.1
    (fun s hs => hSS.2.2.2.2 s ⟨ht00.trans hs.1, hs.2⟩) hbK hL0
    ((D_cont M).mono (Set.prod_mono (Set.Icc_subset_Icc_left ht00) le_rfl))
    (fun y hy => D_T M y hy) hbdd hpos hsmall
  obtain ⟨h1, h2, h3, h4⟩ := hps
  have hsI : ps.1 ∈ Set.Ico 0 M.T := ⟨ht00.trans h1, h2⟩
  rcases lt_or_eq_of_le h4 with hlt | heq
  ·
    have := S_up M ps.1 ps.2 (M.boundary ps.1) hsI h3 hlt le_rfl Mx hpos.le
      fun s hs => hglob s ⟨h1.trans hs.1, hs.2.le⟩ _ (h3.trans hlt)
    rw [hpsD] at this
    have hb0 : 0 < M.boundary ps.1 := h3.trans hlt
    have : Mx * ps.2 / M.boundary ps.1 < Mx := by
      rw [div_lt_iff₀ hb0]; nlinarith
    linarith
  ·
    set s := ps.1 with hs
    set β := M.boundary s with hβ
    have hβ0 : 0 < β := by rw [← heq]; exact h3
    have hsf := smooth_fit_right M s hsI hβ0
    have hUd := U_differentiableAt M M.boundary (hb_meas M) s β hsI hβ0
    have hT1 := second_diff_tendsto (M.U M.boundary s) β hUd
    have hlim := (hT1.sub hsf).sub_const 1
    have hval : (0:ℝ) - (-1) - 1 = 0 := by ring
    rw [hval] at hlim
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), (M.U M.boundary s (β + ε) + M.U M.boundary s (β - ε)
        - 2 * M.U M.boundary s β) / ε - (M.value s (β + ε) - M.value s β) / ε - 1
        ≤ -Mx / β := by
      have hβnhds : Set.Ioo (0:ℝ) β ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hβ0
      filter_upwards [hβnhds] with ε hε
      have hD0 : DD M s β = Mx := by have := hpsD; rw [heq] at this; exact this
      have hDp : DD M s (β + ε) ≤ Mx := hglob s ⟨h1, h2.le⟩ _ (by linarith [hε.1])
      have hDm : DD M s (β - ε) ≤ Mx * (β - ε) / β :=
        S_up M s (β - ε) β hsI (by linarith [hε.2]) (by linarith [hε.1]) le_rfl Mx hpos.le
          fun s' hs' => hglob s' ⟨h1.trans hs'.1, hs'.2.le⟩ _ hβ0
      have hVm : M.value s (β - ε) = M.K - (β - ε) :=
        V_S M s _ hsI (by linarith [hε.2]) (by linarith [hε.1])
      have hVb : M.value s β = M.K - β := V_S M s _ hsI hβ0 le_rfl
      unfold DD at hD0 hDp hDm
      rw [hVm] at hDm
      rw [hVb] at hD0
      have hε0 : 0 < ε := hε.1
      rw [div_sub_div_same, div_sub_one hε0.ne', div_le_iff₀ hε0]
      rw [hVb]
      have : Mx * (β - ε) / β = Mx - Mx * ε / β := by field_simp
      rw [this] at hDm
      have : -Mx / β * ε = -(Mx * ε / β) := by ring
      rw [this]
      linarith
    have := le_of_tendsto hlim hev
    have : 0 < Mx / β := div_pos hpos hβ0
    have : -Mx / β = -(Mx / β) := by ring
    linarith

theorem min_part (M : Model Ω) (t0 : ℝ) (ht0 : t0 ∈ Set.Ioo 0 M.T) :
    sSup ((fun p : ℝ × ℝ => -DD M p.1 p.2) '' Sp M.boundary t0 M.T) ≤ 0 := by
  have hSS := stopping_structure M
  set Mn := sSup ((fun p : ℝ × ℝ => -DD M p.1 p.2) '' Sp M.boundary t0 M.T) with hMn
  by_contra hpos
  push Not at hpos
  have ht00 : 0 ≤ t0 := ht0.1.le
  set L0 := M.boundary t0 with hL0def
  have hL0 : 0 < L0 := b_pos M t0 ht0
  have hbdd := negD_bddAbove M t0 ht00
  have hle : ∀ p ∈ Sp M.boundary t0 M.T, -Mn ≤ DD M p.1 p.2 := fun p hp => by
    have := le_csSup hbdd ⟨p, hp, rfl⟩
    simp only at this
    linarith
  have hglob := glob_low M t0 ht00 (-Mn) (by linarith) hle
  have hbK : ∀ s ∈ Set.Icc t0 M.T, M.boundary s ≤ M.K := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with h | h
    · exact (hSS.2.2.1 s ⟨ht00.trans hs.1, h⟩).2.le
    · rw [h, hSS.2.1]
  have hsmall : ∀ p ∈ Sp M.boundary t0 M.T, p.2 < L0 → -DD M p.1 p.2 ≤ Mn * p.2 / L0 := by
    intro p hp hpL
    have := S_low M p.1 p.2 L0 ⟨ht00.trans hp.1, hp.2.1⟩ hp.2.2.1 hpL (hSS.1 hp.1) (-Mn)
      (by linarith)
      fun s hs => hle (s, L0) ⟨hp.1.trans hs.1, hs.2, hL0, hSS.1 (hp.1.trans hs.1)⟩
    have e : -Mn * p.2 / L0 = -(Mn * p.2 / L0) := by ring
    linarith
  have hEc : ContinuousOn (fun p : ℝ × ℝ => (fun t x => -DD M t x) p.1 p.2)
      (Set.Icc t0 M.T ×ˢ Set.Ioi 0) :=
    ((D_cont M).mono (Set.prod_mono (Set.Icc_subset_Icc_left ht00) le_rfl)).neg
  obtain ⟨ps, hps, hpsD⟩ := attain M.T t0 M.K L0 M.boundary (fun t x => -DD M t x) hSS.1
    (fun s hs => hSS.2.2.2.2 s ⟨ht00.trans hs.1, hs.2⟩) hbK hL0 hEc
    (fun y hy => by simp [D_T M y hy]) hbdd hpos hsmall
  obtain ⟨h1, h2, h3, h4⟩ := hps
  have hsI : ps.1 ∈ Set.Ico 0 M.T := ⟨ht00.trans h1, h2⟩
  set s := ps.1 with hs
  set y := ps.2 with hy
  have hUd := U_differentiableAt M M.boundary (hb_meas M) s y hsI h3
  have hlim := second_diff_tendsto (M.U M.boundary s) y hUd
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), Mn / y ≤ (M.U M.boundary s (y + ε) + M.U M.boundary s (y - ε)
        - 2 * M.U M.boundary s y) / ε := by
    filter_upwards [Ioo_mem_nhdsGT h3] with ε hε
    have hε0 : 0 < ε := hε.1
    have hD0' : -DD M s y = Mn := hpsD
    have hD0 : DD M s y = -Mn := by linarith
    have hDp : -Mn ≤ DD M s (y + ε) := hglob s ⟨h1, h2.le⟩ _ (by linarith)
    have hDm : -Mn * (y - ε) / y ≤ DD M s (y - ε) :=
      S_low M s (y - ε) y hsI (by linarith [hε.2]) (by linarith) h4 (-Mn) (by linarith)
        fun s' hs' => hglob s' ⟨h1.trans hs'.1, hs'.2.le⟩ _ h3
    have hVm : M.value s (y - ε) = M.K - (y - ε) :=
      V_S M s _ hsI (by linarith [hε.2]) (by linarith)
    have hVy : M.value s y = M.K - y := V_S M s _ hsI h3 h4
    have hVp : M.K - (y + ε) ≤ M.value s (y + ε) := V_ge M s _ (by linarith)
    unfold DD at hD0 hDp hDm
    rw [hVm] at hDm
    rw [hVy] at hD0
    rw [le_div_iff₀ hε0]
    have : -Mn * (y - ε) / y = -Mn + Mn * ε / y := by field_simp; ring
    rw [this] at hDm
    have : Mn / y * ε = Mn * ε / y := by ring
    rw [this]
    linarith
  have := ge_of_tendsto hlim hev
  have : 0 < Mn / y := div_pos hpos h3
  linarith

theorem D_zero (M : Model Ω) (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) : DD M t x = 0 := by
  have key : ∀ t0 ∈ Set.Ioo 0 M.T, ∀ t ∈ Set.Icc t0 M.T, DD M t x = 0 := by
    intro t0 ht0 t ht
    have ht00 : 0 ≤ t0 := ht0.1.le
    have hup := glob_up M t0 ht00 0 le_rfl (fun p hp => by
      have := le_csSup (D_bddAbove M t0 ht00) ⟨p, hp, rfl⟩
      exact this.trans (max_part M t0 ht0)) t ht x hx
    have hlow := glob_low M t0 ht00 0 le_rfl (fun p hp => by
      have := le_csSup (negD_bddAbove M t0 ht00) ⟨p, hp, rfl⟩
      have h2 := min_part M t0 ht0
      simp only at this
      linarith) t ht x hx
    linarith
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  ·
    subst h0
    have hc := (D_cont M) (0, x) ⟨⟨le_rfl, M.T_pos.le⟩, hx⟩
    have hmap : Tendsto (fun s : ℝ => (s, x)) (𝓝[>] 0) (𝓝[Set.Icc 0 M.T ×ˢ Set.Ioi 0] (0, x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk continuous_const).tendsto (0:ℝ)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT M.T_pos] with s hs
        exact ⟨⟨hs.1.le, hs.2.le⟩, hx⟩
    have h1 := hc.tendsto.comp hmap
    have h2 : Tendsto (fun s : ℝ => DD M s x) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT M.T_pos] with s hs
      exact (key s hs s ⟨le_rfl, hs.2.le⟩).symm
    exact tendsto_nhds_unique h1 h2
  · rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact key t ⟨hpos, hlt⟩ t ⟨le_rfl, ht.2⟩
    · rw [heq]; exact D_T M x hx

end PremAux

open PremAux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) :
    M.value t x =
      Real.exp (-M.r * (M.T - t)) *
        (∫ ω, M.payoff (M.stock x (M.T - t).toNNReal ω) ∂M.P) +
      M.r * M.K * (∫ u in (0 : ℝ)..(M.T - t), Real.exp (-M.r * u) *
        (M.P {ω | M.stock x u.toNNReal ω ≤ M.boundary (t + u)}).toReal) := by
  have h := D_zero M t x ht hx
  unfold DD at h
  show M.value t x = M.U M.boundary t x
  linarith
