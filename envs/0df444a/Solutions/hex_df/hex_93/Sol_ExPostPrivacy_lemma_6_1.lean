-- Prove2me | solution 1 for ExPostPrivacy.lemma_6_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:34:00.612655+00:00
-- url     : https://prove2.me/submissions/35daf618-cb0c-4995-881a-0fb595641028
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_34.hex_55.Thm_ExPostPrivacy_reverse_optional
import Theorems.hex_bd.hex_ea.Thm_ExPostPrivacy_whitehouse_lemma_A_2
import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy
open Filter

private theorem above_line {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ w ∂μ, ∃ b : ℝ, ∀ t : ℝ≥0, B t w < a*t + b := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  let β := min (δ : ℝ) (1/2)
  have hb : 0 < β := lt_min hδ (by norm_num)
  have hb' : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let b := -Real.log β / (2*a)
  have hc : 0 < b := div_pos (neg_pos.mpr (Real.log_neg hb hb')) (by positivity)
  have hab : Real.exp (-(2*a*b)) = β := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity), neg_neg, Real.exp_log hb]
  refine (measure_mono ?_).trans ((whitehouse_lemma_A_2 μ B hB β hb hb' a b ha hc hab).le.trans ?_)
  · intro w hw
    by_contra hn
    exact hw ⟨b,fun t => lt_of_not_ge (fun h => hn ⟨t,h⟩)⟩
  · rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

private theorem sublinear {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) :
    ∀ᵐ w ∂μ, Tendsto (fun t : ℝ≥0 => B t w / t) atTop (nhds 0) := by
  have hu (n : ℕ) := above_line μ B hB (1 / ((n:ℝ)+1)) (by positivity)
  have hl (n : ℕ) := above_line μ (-B) hB.neg (1 / ((n:ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hu, ae_all_iff.mpr hl] with w hw hw'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨b,hb⟩ := hw n
  obtain ⟨c,hc⟩ := hw' n
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hp := sub_pos.mpr hn
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (b / (ε - 1/((n:ℝ)+1)))),
    ht.eventually (eventually_gt_atTop (c / (ε - 1/((n:ℝ)+1))))] with t ht' hb' hc'
  rw [Real.dist_eq, sub_zero, abs_lt, lt_div_iff₀ ht', div_lt_iff₀ ht']
  have hneg : -(B t w) < 1 / ((n:ℝ)+1) * t + c := hc t
  constructor <;> linarith [(div_lt_iff₀ hp).mp hb', (div_lt_iff₀ hp).mp hc', hb t]

private theorem gaussExp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (u : ℝ≥0) (hX : HasLaw X (gaussianReal 0 u) μ) (r : ℝ) :
    (∫ w, Real.exp (r*X w - u*r^2/2) ∂μ) = 1 := by
  simp_rw [sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, ← mgf, mgf_gaussianReal hX.map_eq, zero_mul, zero_add,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem reverse_cond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (r : ℝ) (t s : ℝ≥0) (ht : 0 < t) (hs : 0 < s) (hst : s < t)
    (A : Set Ω) (hA : MeasurableSet[reverseField B t] A) :
    (∫ w in A, backwardExp B r s w ∂μ) = ∫ w in A, backwardExp B r t w ∂μ := by
  let G := fun (u : ℝ≥0) w => (u:ℝ) * B (1/u) w
  have hG : IsPreBrownianReal G μ := hB.inv
  let u := 1/t
  let v := 1/s
  have huv : u ≤ v := one_div_le_one_div_of_le hs hst.le
  let X := fun w => G (u + (v-u)) w - G u w
  let Y := fun w (i : Set.Iic u) => G i.val w
  let J := fun y : Set.Iic u → ℝ => fun i : Set.Ici t =>
    (i.val:ℝ) * y ⟨1/i.val, one_div_le_one_div_of_le ht i.property⟩
  have hj : Measurable J := measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply _))
  have hJ (w : Ω) : J (Y w) = (fun i : Set.Ici t => B i.val w) := by
    funext i
    have hi : 0 < (i.val:ℝ) := ht.trans_le i.property
    simp [J,Y,G,← mul_assoc,hi.ne']
  have hy : Measurable Y := measurable_pi_lambda _ (fun i => measurable_const.mul (hm _))
  have hx : Measurable X := (measurable_const.mul (hm _)).sub (measurable_const.mul (hm _))
  obtain ⟨U,hU,rfl⟩ := hA
  have hu : MeasurableSet ((fun w (i : Set.Ici t) => B i.val w) ⁻¹' U) :=
    (measurable_pi_lambda _ (fun i => hm i.val)) hU
  let p := fun x : ℝ => Real.exp (r*x - ((v-u:ℝ≥0):ℝ)*r^2/2)
  let q := (J ⁻¹' U).indicator (fun y => Real.exp (r*y ⟨u,by simp⟩ - u*r^2/2))
  have hq : Measurable q := Measurable.indicator (by fun_prop) (hj hU)
  have hp : Measurable p := by fun_prop
  have hi : IndepFun X Y μ :=
    (hG.indepFun_shift u).comp (measurable_pi_apply (v-u)) measurable_id
  have hX : HasLaw X (gaussianReal 0 (v-u)) μ := (hG.shift u).hasLaw_eval (v-u)
  have he := hi.integral_fun_comp_mul_comp hx.aemeasurable hy.aemeasurable
    hp.aestronglyMeasurable hq.aestronglyMeasurable
  have h1 : (∫ w, p (X w) ∂μ) = 1 := gaussExp μ X (v-u) hX r
  rw [h1,one_mul] at he
  have h2 (w : Ω) : q (Y w) =
      ((fun w (i : Set.Ici t) => B i.val w) ⁻¹' U).indicator (backwardExp B r t) w := by
    have hiff : Y w ∈ J ⁻¹' U ↔ w ∈ (fun w (i : Set.Ici t) => B i.val w) ⁻¹' U := by
      rw [Set.mem_preimage,Set.mem_preimage,hJ]
    unfold q
    by_cases hz : Y w ∈ J ⁻¹' U
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (hiff.mp hz)]
      simp only [backwardExp,Y,G,u,one_div,inv_inv,NNReal.coe_inv]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (mt hiff.mpr hz)]
  have h3 (w : Ω) : p (X w) * backwardExp B r t w = backwardExp B r s w := by
    simp only [p,X,backwardExp,← Real.exp_add,add_tsub_cancel_of_le huv,NNReal.coe_sub huv]
    simp only [G,u,v,one_div,inv_inv,NNReal.coe_inv]
    congr 1
    ring
  rw [← integral_indicator hu,← integral_indicator hu]
  simp_rw [h2] at he
  refine Eq.trans (integral_congr_ae ?_) he
  apply ae_of_all
  intro w
  simp only [Set.indicator]
  split
  · exact (h3 w).symm
  · simp


theorem solution {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t)) (r : ℝ) :
    (∀ t : ℝ≥0, 0 < t →
      Measurable[reverseField B t] (backwardExp B r t) ∧
      Integrable (backwardExp B r t) μ ∧
      (∫ w, backwardExp B r t w ∂μ) = 1 ∧
      ∀ s : ℝ≥0, 0 < s → s < t → ∀ A : Set Ω, MeasurableSet[reverseField B t] A →
        (∫ w in A, backwardExp B r s w ∂μ) = ∫ w in A, backwardExp B r t w ∂μ) ∧
    (∀ᵐ w ∂μ, Filter.Tendsto (fun t => backwardExp B r t w) Filter.atTop (nhds 1)) ∧
    ∀ T : Ω → ℝ≥0, reverseStop B T → (∀ᵐ w ∂μ, 0 < T w) →
      Integrable (fun w => backwardExp B r (T w) w) μ ∧
      (∫ w, backwardExp B r (T w) w ∂μ) ≤ 1 := by
  have h (t : ℝ≥0) (ht : 0 < t) :
      Measurable[reverseField B t] (backwardExp B r t) ∧
      Integrable (backwardExp B r t) μ ∧
      (∫ w, backwardExp B r t w ∂μ) = 1 ∧
      ∀ s : ℝ≥0, 0 < s → s < t → ∀ A : Set Ω, MeasurableSet[reverseField B t] A →
        (∫ w in A, backwardExp B r s w ∂μ) = ∫ w in A, backwardExp B r t w ∂μ := by
    have h1 : (∫ w, backwardExp B r t w ∂μ) = 1 := by
      refine Eq.trans (integral_congr_ae ?_) (gaussExp μ _ (1/t) (hB.inv.hasLaw_eval (1/t)) r)
      apply ae_of_all
      intro w
      simp only [backwardExp,one_div,inv_inv,NNReal.coe_inv]
      congr 1
      ring
    refine ⟨?_,?_,h1,fun s hs hst => reverse_cond μ B hB hm r t s ht hs hst⟩
    · have hh : Measurable[reverseField B t] (B t) :=
        (measurable_pi_apply (⟨t,by simp⟩ : Set.Ici t)).comp
          (comap_measurable (fun w (i : Set.Ici t) => B i.val w))
      exact (((measurable_const.mul hh).div measurable_const).sub measurable_const).exp
    · by_contra hn
      rw [integral_undef hn] at h1
      exact zero_ne_one h1
  refine ⟨h,?_,?_⟩
  · filter_upwards [sublinear μ B hB] with w hw
    have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hx := ((hw.const_mul r).sub ((tendsto_const_nhds (x := r^2/2)).div_atTop ht)).rexp
    simpa only [backwardExp,mul_zero,sub_zero,Real.exp_zero,div_mul_eq_div_div, mul_div_assoc] using hx
  · apply reverse_optional μ B hm (backwardExp B r) 1
      (fun t _ w => (Real.exp_pos _).le) _ h
    filter_upwards [hB.cont] with w hw
    intro t ht
    have ht' : (t:ℝ) ≠ 0 := ne_of_gt (show 0 < (t:ℝ) from ht)
    unfold backwardExp
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
