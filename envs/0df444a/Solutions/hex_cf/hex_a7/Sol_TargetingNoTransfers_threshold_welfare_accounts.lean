-- Prove2me | solution 1 for TargetingNoTransfers.threshold_welfare_accounts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:31.948843+00:00
-- url     : https://prove2.me/submissions/3f1e967e-87d6-4bf9-ad8b-6dcbb04edc56

import Theorems.hex_0a.hex_ae.Thm_TargetingNoTransfers_two_threshold_menu
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
open MeasureTheory TargetingNoTransfers
open scoped MeasureTheory

private lemma simplex_meas : MeasurableSet (simplex 2) := by
  change MeasurableSet ({x : Pt 2 | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
  apply MeasurableSet.inter
  · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
  · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

private lemma on_simplex (P : Primitives 2) : ∀ᵐ θ ∂P.G, θ ∈ simplex 2 :=
  (ae_restrict_mem simplex_meas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma prob_law (P : Primitives 2) (hP : P.Standing) : IsProbabilityMeasure P.G := by
  have h := hP.2.2.1
  have hi : Integrable P.g ((volH 2).restrict (simplex 2)) := by
    by_contra hn
    have := integral_undef hn
    linarith [h.1]
  constructor
  rw [Primitives.G, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (h.2.1.mono fun _ hx => hx.le), h.1, ENNReal.ofReal_one]

private lemma no_tie (P : Primitives 2) (t : ℝ) : ∀ᵐ θ ∂P.G, θ 1 ≠ t := by
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_iff.mpr
  rw [Measure.restrict_apply (by simpa using measurableSet_eq_fun (by fun_prop : Measurable (fun θ : Pt 2 => θ 1)) (measurable_const (a := t)))]
  have sub : {x : Pt 2 | ¬ x 1 ≠ t} ∩ simplex 2 ⊆ {mk ![1-t,t]} := by
    rintro θ ⟨hc, ht⟩
    have h1 : θ 1 = t := not_not.mp hc
    have hh := ht.2
    rw [Fin.sum_univ_two,h1] at hh
    apply Set.mem_singleton_iff.mpr
    ext i; fin_cases i <;> simp [mk,h1] <;> linarith
  apply measure_mono_null sub
  haveI := Measure.nullSingletonClass_hausdorff (Pt 2) (by norm_num : (0:ℝ)<1)
  simp [volH,hausdorffNorm]

private lemma cutoff (q : Pt 2) (hq : ∀ i, 0 < q i) :
    theta0 q 1 = q 0 / (q 0 + q 1) := by
  simp [theta0,mk,Fin.sum_univ_two]
  field_simp [(hq 0).ne',(hq 1).ne']; ring

private lemma pure_eq (P : Primitives 2) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    x =ᵐ[P.G] fun θ => (q 0 + q 1) • thresholdRule (theta0 q 1) θ := by
  let t := theta0 q 1
  have hsum := add_pos (hx.1 0) (hx.1 1)
  have ht : t*(q 0+q 1) = q 0 := (eq_div_iff hsum.ne').mp (cutoff q hx.1)
  filter_upwards [on_simplex P,no_tie P t] with θ hθ hne
  obtain ⟨i,hi,ei⟩ := hx.2.1 θ hθ
  have htot := hθ.2
  rw [Fin.sum_univ_two] at htot
  have h0 : θ 0 = 1-θ 1 := by linarith
  change x θ = _ • thresholdRule t θ
  rw [ei]
  fin_cases i
  · have h := hi 1
    change θ 1*q 1 ≤ θ 0*q 0 at h
    rw [h0] at h
    have hlt : θ 1 < t := lt_of_le_of_ne ((le_div_iff₀ hsum).2 (by linarith) |>.trans_eq (cutoff q hx.1).symm) hne
    rw [thresholdRule,if_pos hlt]
    ext j; fin_cases j <;> simp [basisVec,mk] <;> linarith
  · have h := hi 0
    change θ 0*q 0 ≤ θ 1*q 1 at h
    rw [h0] at h
    have hge : t ≤ θ 1 := (cutoff q hx.1).trans_le ((div_le_iff₀ hsum).2 (by linarith))
    rw [thresholdRule,if_neg hge.not_gt]
    ext j; fin_cases j <;> simp [basisVec,mk] <;> linarith

private lemma threshold_int (P : Primitives 2) (z : ℝ) (i : Fin 2) :
    ∫ θ, thresholdRule z θ i ∂P.G = phi2 P z i := by
  fin_cases i
  · let S := {θ : Pt 2 | θ 1 ≤ z}
    have hm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
    calc
      _ = ∫ θ, S.indicator (fun _ => z) θ ∂P.G := by
        apply integral_congr_ae
        filter_upwards [no_tie P z] with θ ht
        by_cases hz : θ 1 < z
        · simp [S,thresholdRule,hz,mk,Set.indicator,hz.le]
        · have h := lt_of_le_of_ne (le_of_not_gt hz) (Ne.symm ht)
          simp [S,thresholdRule,hz,mk,Set.indicator,h.not_ge]
      _ = _ := by rw [integral_indicator_const _ hm]; simp [phi2,mk,S,Measure.real,mul_comm]
  · let S := {θ : Pt 2 | z ≤ θ 1}
    have hm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
    calc
      _ = ∫ θ, S.indicator (fun _ => 1-z) θ ∂P.G := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro θ
        by_cases hz : θ 1 < z <;> simp [S,thresholdRule,hz,Set.indicator,mk,not_le.mpr, *]
      _ = _ := by rw [integral_indicator_const _ hm]; simp [phi2,mk,S,Measure.real,mul_comm]

private lemma clears (P : Primitives 2) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) (i : Fin 2) :
    P.s i = (q 0+q 1)*phi2 P (theta0 q 1) i := by
  rw [← (hx.2.2 i).2, ← threshold_int, ← integral_const_mul]
  exact integral_congr_ae ((pure_eq P q x hx).mono (fun θ h => congrArg (fun v : Pt 2 => v i) h))

private lemma scores (z : ℝ) (θ : Pt 2) (hθ : θ ∈ simplex 2) :
    dot θ (thresholdRule z θ) = max (θ 0 * z) (θ 1 * (1-z)) := by
  have h := hθ.2
  rw [Fin.sum_univ_two] at h
  by_cases hz : θ 1 < z
  · rw [thresholdRule, if_pos hz, max_eq_left (by nlinarith [show (θ 0 + θ 1)*z = z by rw [h, one_mul]] : θ 1 * (1-z) ≤ θ 0 * z)]
    simp [dot, Fin.sum_univ_two, mk]
  · rw [thresholdRule, if_neg hz, max_eq_right (by nlinarith [show (θ 0 + θ 1)*z = z by rw [h, one_mul]] : θ 0 * z ≤ θ 1 * (1-z))]
    simp [dot, Fin.sum_univ_two, mk]

private lemma coord_int (P : Primitives 2) [IsProbabilityMeasure P.G] (z : ℝ) (i : Fin 2) :
    Integrable (fun θ => thresholdRule z θ i) P.G := by
  let A := {θ : Pt 2 | θ 1 < z}
  have hm : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  classical
  have H := Integrable.piecewise hm (μ := P.G)
    (integrable_const ((mk ![z,0] : Pt 2) i)).integrableOn
    (integrable_const ((mk ![0,1-z] : Pt 2) i)).integrableOn
  apply H.congr
  apply Filter.Eventually.of_forall
  intro θ
  by_cases hz : θ 1 < z <;> simp [thresholdRule, Set.piecewise, A, hz]

private def W (P : Primitives 2) (z : ℝ) (θ : Pt 2) :=
  P.lam θ * max (z*θ 0) ((1-z)*θ 1)

private lemma welfare_int (P : Primitives 2) (hP : P.Standing) (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    Integrable (W P z) P.G := by
  letI := prob_law P hP
  obtain ⟨_,_,_,_,hmeas,hnon,⟨C,hC⟩,_⟩ := hP
  apply Integrable.of_bound (by unfold W; fun_prop) C
  filter_upwards [on_simplex P] with θ ht
  have h0 := ht.1 0
  have h1 := ht.1 1
  have he := ht.2
  rw [Fin.sum_univ_two] at he
  have hm : max (z*θ 0) ((1-z)*θ 1) ≤ 1 :=
    max_le ((mul_le_of_le_one_left h0 hz'.le).trans (by linarith)) ((mul_le_of_le_one_left h1 (by linarith)).trans (by linarith))
  rw [W,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hnon θ ht) ((mul_nonneg hz.le h0).trans (le_max_left _ _)))]
  exact (mul_le_of_le_one_right (hnon θ ht) hm).trans (hC θ ht)

private lemma dot_scale (θ v : Pt 2) (c : ℝ) : dot θ (c • v) = c*dot θ v := by
  simp [dot,Fin.sum_univ_two]; ring

theorem solution (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    objective1 P.G P.lam x = P.s 0 / phi2 P (theta0 q 1) 0 * w2 P (theta0 q 1) ∧
    ∀ a b ma mb : ℝ, 0 < a → a < b → b < 1 → 0 < ma → 0 < mb →
      ma • phi2 P a + mb • phi2 P b = P.s →
      let y := fun θ => ma • thresholdRule a θ + mb • thresholdRule b θ
      IsFeasible1 P.G P.s y ∧ objective1 P.G P.lam y = ma*w2 P a + mb*w2 P b ∧
      ∀ i, ∫ θ, y θ i ∂P.G = P.s i := by
  letI := prob_law P hP
  constructor
  · have hd : phi2 P (theta0 q 1) 0 ≠ 0 := by
      intro he
      have := clears P q x hx 0
      rw [he,mul_zero] at this
      exact (hP.2.1 0).ne' this
    rw [clears P q x hx 0,mul_div_cancel_right₀ _ hd,w2,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [pure_eq P q x hx, on_simplex P] with θ he ht
    rw [he,dot_scale,scores _ θ ht]
    ring_nf
  · intro a b ma mb ha hab hb hma hmb hclear
    let y := fun θ => ma • thresholdRule a θ + mb • thresholdRule b θ
    have use (i : Fin 2) : ∫ θ, y θ i ∂P.G = P.s i := by
      change ∫ θ, ma * thresholdRule a θ i + mb * thresholdRule b θ i ∂P.G = _
      rw [integral_add ((coord_int P a i).const_mul ma) ((coord_int P b i).const_mul mb),
        integral_const_mul,integral_const_mul,threshold_int,threshold_int]
      exact congrArg (fun v : Pt 2 => v i) hclear
    have menu := two_threshold_menu a b ma mb ha hab hb hma hmb
    refine ⟨⟨?_,?_,fun i => ⟨((coord_int P a i).const_mul ma).add ((coord_int P b i).const_mul mb), (use i).le⟩⟩,?_,use⟩
    · intro θ ht i
      have H := (menu θ ht).1
      change 0 ≤ y θ i
      change y θ ∈ _ at H
      rcases H with H|H|H
      all_goals try replace H := Set.mem_singleton_iff.mp H
      all_goals rw [H]; fin_cases i <;> simp [mk] <;> nlinarith
    · intro θ ht τ ht'
      exact (menu θ ht).2 _ (menu τ ht').1
    · change objective1 P.G P.lam y = _
      calc
        _ = ∫ θ, ma*W P a θ + mb*W P b θ ∂P.G := by
          apply integral_congr_ae
          filter_upwards [on_simplex P] with θ ht
          have hl : dot θ (y θ) = ma*dot θ (thresholdRule a θ)+mb*dot θ (thresholdRule b θ) := by
            simp [dot,y,Fin.sum_univ_two]; ring
          rw [hl,scores _ θ ht,scores _ θ ht]
          simp only [W,mul_comm a,mul_comm b,mul_comm (1-a),mul_comm (1-b)]; ring
        _ = _ := by
          rw [integral_add ((welfare_int P hP a ha (hab.trans hb)).const_mul _) ((welfare_int P hP b (ha.trans hab) hb).const_mul _),integral_const_mul,integral_const_mul]
          rfl
