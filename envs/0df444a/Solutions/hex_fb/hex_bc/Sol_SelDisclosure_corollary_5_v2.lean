-- Prove2me | solution 1 for SelDisclosure.corollary_5_v2
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:09.497648+00:00
-- url     : https://prove2.me/submissions/9146bee3-2dbc-46f2-ba21-5ae60205e0d3

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
open MeasureTheory ProbabilityTheory Filter Topology

open SelDisclosure

noncomputable section

universe u
open scoped ENNReal

private def g : ℝ → ℝ := (Set.Icc 0 1).indicator (fun x : ℝ => 2 - 2*x)

private theorem gi : Integrable g :=
  (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

private theorem gt : ∫ x, g x = 1 := by
  unfold g
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (by exact (show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  norm_num [intervalIntegral.integral_const, integral_id]

private theorem gd : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter g n) (Set.Iic x) x := by
  suffices h : ∀ n, ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ Set.EqOn (leftDerivIter g n) f (Set.Ioc 0 1) by
    intro n x hx
    obtain ⟨f,hf,he⟩ := h n
    apply ((hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      _ (he hx)).differentiableWithinAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun x => 2 - 2*x, by fun_prop, ?_⟩
    intro x hx
    simp [leftDerivIter, g, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hx)]
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨deriv f, (contDiff_succ_iff_deriv.mp (hf.of_le (show ⊤ + 1 ≤ _ from le_top))).2.2, ?_⟩
    intro x hx
    rw [leftDerivIter]
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Iic x)
    apply (hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq _ (he hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩

private abbrev T := ℝ × Fin 3
private abbrev X := ULift.{u} (Fin 3)
private abbrev M := X.{u} → ℝ

private def price (q x : ℝ) :=
  if 0 < x then (if x < 1/2 then (1-x) / ((1-x) + 2*q*(1-2*x)) else 1) else 0

private theorem rangeP {q : ℝ} (hq : 0 < q) (x : ℝ) :
    0 ≤ price q x ∧ price q x ≤ 1 ∧ (0 < x → 0 < price q x) := by
  unfold price
  split_ifs with hx hx'
  · have ha : 0 < 1-x := by linarith
    have hb : 0 < 1-2*x := by linarith
    have hc := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hq) hb
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith), fun _ => by positivity⟩
  · norm_num
  · simp [hx]

private theorem monoP {q : ℝ} (hq : 0 < q) : Monotone (price q) := by
  intro x y h
  by_cases hx : 0 < x
  · by_cases hy : y < 1/2
    · have hx' := h.trans_lt hy
      have hy' := hx.trans_le h
      have pos (z : ℝ) (hz : z < 1/2) : 0 < 1-z+2*q*(1-2*z) :=
        add_pos (by linarith) (mul_pos (mul_pos (by norm_num) hq) (by linarith))
      rw [price,price,if_pos hx,if_pos hx',if_pos hy',if_pos hy,div_le_div_iff₀ (pos x hx') (pos y hy)]
      nlinarith [mul_le_mul_of_nonneg_left h hq.le]
    · have hp : price q y = 1 := by rw [price,if_pos (hx.trans_le h),if_neg hy]
      rw [hp]; exact (rangeP hq _).2.1
  · rw [price, if_neg hx]; exact (rangeP hq _).1

private def prior (q : ℝ) (i : Fin 3) : ℝ := if i = 0 then q/4 else if i = 1 then (3-q)/4 else 1/4
private def model (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 3) : Game 3 X.{u} where
  θ := fun i => if i = 2 then 1 else 0
  θ_mono := by intro i j h; fin_cases i <;> fin_cases j <;> simp +decide at *
  prior := prior q
  prior_nonneg := by intro i; unfold prior; split_ifs <;> linarith [hq.1,hq.2]
  prior_sum := by simp +decide [prior,Fin.sum_univ_three]; ring
  f := fun i d => if i = 0 then (if d.down = 1 then 0 else 1/2) else if d.down = i then 1 else 0
  f_nonneg := by intro i d; split_ifs <;> norm_num
  f_sum := by
    intro i
    refine (Fintype.sum_equiv Equiv.ulift _ (fun d => if i = 0 then
      (if d = (1 : Fin 3) then (0 : ℝ) else 1/2) else if d = i then 1 else 0) (fun _ => rfl)).trans ?_
    fin_cases i <;> simp +decide [Fin.sum_univ_three] <;> norm_num
  g := fun _ => g
  g_nonneg := by
    intro j x
    unfold g
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; linarith [hx.2]
    · simp [hx]
  g_support := fun _ _ hx => Set.indicator_of_notMem hx _
  g_integrable := fun _ => gi
  g_total := fun _ => gt

variable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 3)

private theorem mainData : MainTextData (model.{u} q hq) := by
  refine ⟨g, fun _ => rfl, ?_, by simp [g], gd⟩
  exact (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).continuousOn.congr
    (fun _ hx => Set.indicator_of_mem hx _)

private theorem regular : Regular (model.{u} q hq) := by
  refine ⟨?_,?_,?_⟩
  · intro i; change 0 < prior q i; unfold prior; split_ifs <;> linarith [hq.1,hq.2]
  · intro i j h
    have h0 := congrFun h ⟨0⟩
    have h1 := congrFun h ⟨1⟩
    fin_cases i <;> fin_cases j <;> simp +decide [model] at h0 h1 ⊢
  · intro i x hx
    change 0 < g x
    rw [g,Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx)]
    linarith [hx.2]

private def belief (q : ℝ) (m : M.{u}) (j : Fin 3) : ℝ :=
  if j = 2 then price q (m ⟨2⟩) else if j = 1 then (if 0 < m ⟨2⟩ then 0 else 1)
  else if 0 < m ⟨2⟩ then 1 - price q (m ⟨2⟩) else 0

private theorem bm (j : Fin 3) : Measurable (fun m : M.{u} => belief q m j) := by
  have mp : Measurable (price q) := by
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    · apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
    · exact measurable_const
  have hs : MeasurableSet {m : M.{u} | 0 < m ⟨2⟩} :=
    measurableSet_lt measurable_const (measurable_pi_apply _)
  unfold belief
  apply Measurable.ite (MeasurableSet.const _)
  · exact mp.comp (measurable_pi_apply _)
  apply Measurable.ite (MeasurableSet.const _)
  · exact Measurable.ite hs measurable_const measurable_const
  exact Measurable.ite hs (measurable_const.sub (mp.comp (measurable_pi_apply _))) measurable_const

private theorem val (m : M.{u}) : postMean (model.{u} q hq) (belief q) m = price q (m ⟨2⟩) := by
  simp +decide [postMean,model,belief,Fin.sum_univ_three]

private def report (t : T) : M.{u} := fun d =>
  if d.down = 1 then (if t.2 = 1 then t.1 else 0)
  else if d.down = 2 then (if t.2 = 0 then t.1/2 else if t.2 = 2 then t.1 else 0) else 0

private theorem rm : Measurable report.{u} := by
  apply measurable_pi_lambda
  intro d
  have hs (i : Fin 3) : MeasurableSet {t : T | t.2 = i} :=
    measurable_snd (measurableSet_singleton _)
  apply Measurable.ite (MeasurableSet.const _)
  · exact Measurable.ite (hs 1) measurable_fst measurable_const
  apply Measurable.ite (MeasurableSet.const _)
  · exact Measurable.ite (hs 0) (measurable_fst.div_const _)
      (Measurable.ite (hs 2) measurable_fst measurable_const)
  exact measurable_const

private def σ := Kernel.deterministic _ rm.{u}

private theorem valid (t : T) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    CanSend (dataset (model.{u} q hq) t) (report t) ∧
    report.{u} t ⟨2⟩ = dataset (model.{u} q hq) t ⟨2⟩ ∧
    report.{u} t ∈ completeDatasets (model q hq) := by
  rcases t with ⟨x,i⟩
  have hx : 0 ≤ x := ht.1
  have hx' : x ≤ 1 := ht.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨d⟩; fin_cases d <;> fin_cases i <;> simp +decide [report] <;> linarith
  · rintro ⟨d⟩; fin_cases d <;> fin_cases i <;> simp +decide [dataset,report,model] <;> linarith
  · fin_cases i <;> simp +decide [dataset,report,model,div_eq_mul_inv]
  · fin_cases i
    · refine ⟨x/2,⟨by linarith,by linarith⟩,2,?_⟩
      ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]
    · refine ⟨x,ht,1,?_⟩
      ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]
    · refine ⟨x,ht,2,?_⟩
      ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]

private theorem best (t : T) (m) (hm : CanSend (dataset (model.{u} q hq) t) m) :
    postMean (model.{u} q hq) (belief q) m ≤ price q (dataset (model.{u} q hq) t ⟨2⟩) := by
  rw [val]; exact monoP hq.1 (hm.2 _)

private theorem pay (t : T) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    outcomeAt (model.{u} q hq) (belief q) (dataset (model q hq) t) =
      price q (dataset (model.{u} q hq) t ⟨2⟩) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, (valid hq t ht).1, ?_⟩, ?_⟩
  · rw [val, (valid hq t ht).2.1]
  · rintro _ ⟨m,hm,rfl⟩; exact best hq t _ hm

private instance finiteTypes (G : Game 3 X.{u}) : IsFiniteMeasure (typeLaw G) := by
  constructor
  rw [typeLaw, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have := isFiniteMeasure_withDensity_ofReal (G.g_integrable j).hasFiniteIntegral
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private def scale (i : Fin 3) : ℝ := if i = 0 then 2 else 1
private def wt (q : ℝ) (i : Fin 3) (x : ℝ) := prior q i * scale i * g (scale i * x)
private def point (i : Fin 3) (x : ℝ) : T × M.{u} := ((scale i * x,i),report (scale i * x,i))
private theorem gm : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Icc

private theorem integrate (F : T × M.{u} → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂jointLaw (model q hq) σ =
      ∫⁻ x : ℝ, ∑ i, ENNReal.ofReal (wt q i x) * F (point i x) := by
  have hg : Measurable (fun t => (t,report.{u} t)) := measurable_id.prodMk rm
  have hi (i : Fin 3) : Measurable (fun x : ℝ => ENNReal.ofReal (wt q i x) * F (point i x)) := by
    have hp : Measurable (point.{u} i) := hg.comp (by fun_prop : Measurable (fun x => (scale i * x,i)))
    exact Measurable.mul (Measurable.ennreal_ofReal (measurable_const.mul (gm.comp (by fun_prop)))) (hF.comp hp)
  rw [jointLaw,σ, Measure.compProd_deterministic,lintegral_map hF hg,typeLaw,
    lintegral_finsetSum_measure, lintegral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hg' : Measurable (fun t => F (t,report t)) := hF.comp hg
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hg' (by fun_prop)]
  let f := fun x : ℝ => ENNReal.ofReal (g x) * F ((x,i), report (x,i))
  have hfi : Measurable f := gm.ennreal_ofReal.mul (hg'.comp (by fun_prop : Measurable (fun x : ℝ => (x,i))))
  have hs : 0 < scale i := by unfold scale; split <;> norm_num
  have he : ∫⁻ x, f x = ENNReal.ofReal (scale i) * ∫⁻ x, f (scale i * x) := by
    have hv := Real.smul_map_volume_mul_left hs.ne'
    rw [abs_of_pos hs] at hv
    rw [← lintegral_map hfi (by fun_prop : Measurable (fun x : ℝ => scale i*x))]
    simpa [lintegral_smul_measure,smul_eq_mul] using (congrArg (fun μ => ∫⁻ x, f x ∂μ) hv.symm)
  change ENNReal.ofReal (prior q i) * (∫⁻ x, F ((x,i),report (x,i)) ∂volume.withDensity (fun x => ENNReal.ofReal (g x))) = _
  have hf' : Measurable (fun x => F ((x,i),report (x,i))) :=
    hg'.comp (by fun_prop : Measurable (fun x : ℝ => (x,i)))
  rw [lintegral_withDensity_eq_lintegral_mul _ gm.ennreal_ofReal hf']
  change ENNReal.ofReal (prior q i) * (∫⁻ x, f x) = _
  have hh : Measurable (fun x : ℝ => f (scale i*x)) := hfi.comp (by fun_prop)
  rw [he, ← mul_assoc, ← lintegral_const_mul _ hh]
  apply lintegral_congr
  intro x
  have hp : 0 ≤ prior q i := (model.{u} q hq).prior_nonneg i
  unfold wt f point
  rw [ENNReal.ofReal_mul (mul_nonneg hp hs.le), ENNReal.ofReal_mul hp]
  simp only [mul_assoc]

include hq in
private theorem pairBalance {x : ℝ} (hx : x ≠ 0) (j : Fin 3) :
    (wt q 0 x + wt q 2 x) * belief q (point.{u} 2 x).2 j =
      (if j = 0 then wt q 0 x else 0) + (if j = 2 then wt q 2 x else 0) := by
  by_cases hx0 : 0 < x
  · by_cases hx1 : x < 1/2
    · have h0 : 2*x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have h2 : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have hh : 0 < (1-x)+2*q*(1-2*x) :=
        add_pos (by linarith) (mul_pos (mul_pos (by norm_num) hq.1) (by linarith))
      have hs : wt q 0 x + wt q 2 x = ((1-x)+2*q*(1-2*x))/2 := by
        simp +decide [wt,prior,scale,g, Set.indicator_of_mem h0, Set.indicator_of_mem h2]; ring
      have ht : (wt q 0 x + wt q 2 x) * price q x = wt q 2 x := by
        rw [hs, price, if_pos hx0, if_pos hx1, div_mul_eq_mul_div,
          mul_div_cancel₀ _ hh.ne']
        simp +decide [wt,prior,scale,g,Set.indicator_of_mem h2]; ring
      fin_cases j <;> simp +decide [belief,point,report,scale,hx0,mul_sub,ht] <;> linarith
    · have hg : g (2*x) = 0 := by
        by_cases he : 2*x = 1
        · simp [he,g]
        · have hn : 2*x ∉ Set.Icc (0:ℝ) 1 := by intro h; linarith [lt_of_le_of_ne h.2 he]
          exact Set.indicator_of_notMem hn _
      rw [one_div] at hx1
      fin_cases j <;> simp +decide [wt,scale,hg,belief,point,report,price,hx0,hx1]
  · have hg (i : Fin 3) : wt q i x = 0 := by
      have hz : scale i * x ∉ Set.Icc (0:ℝ) 1 := by
        have ht := lt_of_le_of_ne (le_of_not_gt hx0) hx
        intro h; have hn := h.1; unfold scale at hn; split at hn <;> linarith
      simp [wt,g,hz]
    simp [hg]

private theorem bayes : BayesConsistent (model.{u} q hq) σ (belief q) := by
  classical
  refine ⟨bm,?_⟩
  intro j A hA
  let B : Set (T × M.{u}) := {p | p.1.2 = j ∧ p.2 ∈ A}
  have hb : MeasurableSet B := (measurable_fst (measurable_snd (measurableSet_singleton _))).inter
    (measurable_snd hA)
  let F : T × M.{u} → ℝ≥0∞ := fun p => A.indicator (fun m => ENNReal.ofReal (belief q m j)) p.2
  have hm : Measurable F := ((bm j).ennreal_ofReal.indicator hA).comp measurable_snd
  change jointLaw (model.{u} q hq) σ B = _
  rw [← lintegral_indicator_one hb, integrate hq (B.indicator 1) (measurable_const.indicator hb),
    ← lintegral_indicator hA,msgLaw,lintegral_map ((bm j).ennreal_ofReal.indicator hA) measurable_snd]
  change _ = ∫⁻ p, F p ∂jointLaw (model q hq) σ
  rw [integrate hq F hm]
  apply lintegral_congr_ae
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  have same : (point.{u} 0 x).2 = (point.{u} 2 x).2 := by
    ext ⟨d⟩; fin_cases d <;> simp +decide [point,scale,report] <;> ring
  have single : belief q (point.{u} 1 x).2 j = if j = 1 then 1 else 0 := by
    fin_cases j <;> simp +decide [belief,point,scale,report,price]
  have wn (i : Fin 3) : 0 ≤ wt q i x := by
    have hp : 0 ≤ prior q i := (model.{u} q hq).prior_nonneg i
    have hs : 0 ≤ scale i := by unfold scale; split <;> norm_num
    exact mul_nonneg (mul_nonneg hp hs) ((model.{u} q hq).g_nonneg i _)
  have hp := congrArg ENNReal.ofReal (pairBalance.{u} hq hx j)
  rw [ENNReal.ofReal_mul (add_nonneg (wn _) (wn _)), ENNReal.ofReal_add (wn _) (wn _),
    ENNReal.ofReal_add (by split <;> simp [wn]) (by split <;> simp [wn]), add_mul] at hp
  simp only [Fin.sum_univ_three, F, B, Set.indicator,Set.mem_ofPred_eq, Pi.one_apply, same]
  rw [show (point.{u} 0 x).1.2 = 0 by rfl,show (point.{u} 1 x).1.2 = 1 by rfl,
      show (point.{u} 2 x).1.2 = 2 by rfl,single]
  conv_lhs => rw [add_right_comm]
  conv_rhs => rw [add_right_comm]
  apply congrArg₂ (· + ·)
  · by_cases h2 : (point.{u} 2 x).2 ∈ A
    · fin_cases j <;> simpa +decide [h2] using hp.symm
    · simp [h2]
  · by_cases hj : j = 1 <;> by_cases h1 : (point.{u} 1 x).2 ∈ A <;>
      simp [hj,h1,eq_comm]

private theorem eqm : IsImitationEq_v2 (model.{u} q hq) σ (belief q) := by
  classical
  refine ⟨⟨by unfold σ; infer_instance, ?_,bayes hq,?_⟩,?_,?_⟩
  · intro m
    have hw := rangeP hq.1 (m ⟨2⟩)
    constructor
    · intro j; unfold belief; split_ifs <;> linarith [hw.1,hw.2.1]
    · by_cases hm : 0 < m ⟨2⟩
      · simp +decide [Fin.sum_univ_three,belief,hm]
      · simp +decide [Fin.sum_univ_three,belief,hm,price]
  · intro t ht
    rw [σ,Kernel.deterministic_apply,Measure.dirac_apply]
    apply Set.indicator_of_notMem
    refine not_not.mpr ⟨(valid hq _ ht).1,fun m hm => ?_⟩
    rw [val hq (report t),(valid hq t ht).2.1]
    exact best hq _ _ hm
  · intro t ht
    rw [σ,Kernel.deterministic_apply,Measure.dirac_apply]
    exact Set.indicator_of_notMem (not_not.mpr (valid hq t ht).2.2) _
  · intro t ht
    rw [σ,Kernel.deterministic_apply,pay hq _ (Set.Ioc_subset_Icc_self ht)]
    rcases t with ⟨x,i⟩
    have hx : 0 < x := ht.1
    fin_cases i
    · have hn : report.{u} (x,0) ≠ dataset (model q hq) (x,0) := by
        intro he; have h0 := congrFun he ⟨0⟩
        simp +decide [dataset,model,report] at h0; linarith
      have hp := (rangeP hq.1 (x * 2⁻¹)).2.2 (by positivity)
      constructor
      · intro _
        rw [Measure.dirac_apply,Set.indicator_of_mem]
        · simp
        · exact hn
      · simp +decide [model,dataset,hp]
    · have he : report.{u} (x,1) = dataset (model q hq) (x,1) := by
        ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]
      simp +decide [he,model,dataset,price] at *
    · have he : report.{u} (x,2) = dataset (model q hq) (x,2) := by
        ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]
      simp +decide [he,model,dataset,(rangeP hq.1 x).2.1] at *

private def endType : T := (1,0)
private theorem atEnd : endType.1 ∈ Set.Ioc (0 : ℝ) 1 := by simp [endType]

private def mix : Measure M.{u} := (2 : ℝ≥0∞)⁻¹ • (σ endType) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (dataset (model q hq) endType)

private instance mixProb : IsProbabilityMeasure (mix.{u} hq) := by
  have : IsMarkovKernel σ.{u} := by unfold σ; infer_instance
  constructor
  simp [mix, ENNReal.inv_two_add_inv_two]

private def mixed : Kernel T M.{u} :=
  Kernel.piecewise (measurableSet_singleton endType) (Kernel.const _ (mix hq)) σ

private instance : IsMarkovKernel (mixed.{u} hq) := by
  have : IsMarkovKernel σ.{u} := by unfold σ; infer_instance
  unfold mixed
  infer_instance

private theorem same (t : T) (ht : t ≠ endType) : mixed.{u} hq t = σ t := by
  simp [mixed,Kernel.piecewise_apply,ht]

private theorem changed : mixed.{u} hq endType = mix hq := by
  simp [mixed, Kernel.piecewise_apply]

private theorem endPay : outcomeAt (model.{u} q hq) (belief q) (dataset (model q hq) endType) = 1 := by
  rw [pay hq _ (Set.Ioc_subset_Icc_self atEnd)]
  simp +decide [endType,price,dataset,model]

private theorem rich : (model.{u} q hq).θ endType.2 <
    outcomeAt (model.{u} q hq) (belief q) (dataset (model q hq) endType) := by
  rw [endPay]; simp +decide [model,endType]

private theorem keepZero (S : Set M.{u}) (ho : σ endType S = 0)
    (hn : dataset (model q hq) endType ∉ S) : mixed hq endType S = 0 := by
  rw [changed,mix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,ho,
    Measure.dirac_apply,Set.indicator_of_notMem hn]
  simp

private theorem newEq : IsImitationEq_v2 (model.{u} q hq) (mixed hq) (belief q) := by
  have h := eqm.{u} hq
  have : IsMarkovKernel σ.{u} := h.1.1
  have ht := Set.Ioc_subset_Icc_self atEnd
  have hae : mixed.{u} hq =ᵐ[typeLaw (model q hq)] σ := by
    unfold typeLaw
    rw [EventuallyEq,ae_finsetSum_measure_iff]
    intro i _
    apply Measure.ae_smul_measure
    have hx : ∀ᵐ t ∂(volume.withDensity (fun x => ENNReal.ofReal ((model.{u} q hq).g i x))).map
        (fun x => (x,i)), t ≠ endType := by
      rw [ae_map_iff (by fun_prop) (show MeasurableSet {t | t ≠ endType} from
        (measurableSet_singleton _).compl)]
      have hz : ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal ((model.{u} q hq).g i x)), x ≠ 1 := by
        simp [ae_iff]
      filter_upwards [hz] with x hn
      exact fun he => hn (congrArg Prod.fst he)
    exact hx.mono (fun t hn => same _ t hn)
  have hj : jointLaw (model.{u} q hq) (mixed hq) = jointLaw (model q hq) σ :=
    Measure.compProd_congr hae
  refine ⟨⟨inferInstance,h.1.2.1,?_,?_⟩,?_,?_⟩
  · unfold BayesConsistent msgLaw
    rw [hj]
    exact h.1.2.2.1
  · intro t ht'
    by_cases he : t = endType
    · subst t
      apply keepZero hq _ (h.1.2.2.2 _ ht)
      apply not_not.mpr
      refine ⟨⟨fun d => mul_nonneg ht.1 ((model q hq).f_nonneg _ d),le_rfl⟩,?_⟩
      intro m hm
      rw [val hq (dataset _ _)]
      exact best hq _ m hm
    · rw [same _ _ he]; exact h.1.2.2.2 _ ht'
  · intro t ht'
    by_cases he : t = endType
    · subst t
      exact keepZero hq _ (h.2.1 _ ht) (not_not.mpr ⟨_,ht,endType.2,rfl⟩)
    · rw [same _ _ he]; exact h.2.1 _ ht'
  · intro t ht'
    by_cases he : t = endType
    · subst t
      refine ⟨fun _ => ?_, fun hn => (hn (rich hq)).elim⟩
      rw [changed,mix,Measure.add_apply,Measure.smul_apply,smul_eq_mul,ne_eq, add_eq_zero]
      exact fun hz => (mul_ne_zero (by simp) ((h.2.2 _ atEnd).1 (rich hq))) hz.1
    · rw [same _ _ he]; exact h.2.2 _ ht'

private theorem uniformCounterexample : ¬ (∀ {J : ℕ} {D : Type u} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β),
    ∀ j : Fin J, ∃ zs zss : ℝ, zss < zs ∧ ∀ μ ∈ Set.Ioc (0 : ℝ) 1,
      (zs < μ →
        σ (μ, j) {m | ∃ μ' ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin J,
          G.θ j < G.θ k ∧ m = dataset G (μ', k)}ᶜ = 0 ∧ G.θ j < uhat G β j μ) ∧
      (zss ≤ μ → μ ≤ zs →
        σ (μ, j) = Measure.dirac (dataset G (μ, j)) ∧ uhat G β j μ = G.θ j) ∧
      (μ < zss →
        σ (μ, j) = Measure.dirac (dataset G (μ, j)) ∧ uhat G β j μ < G.θ j)) := by
  intro h
  have h1 : (1:ℝ) ∈ Set.Ioo (0:ℝ) 3 := by norm_num
  obtain ⟨a,b,hab,hrest⟩ := h (model.{u} 1 h1) (mainData _) (regular _) _ _ (newEq _) 0
  have hr := hrest 1 atEnd
  have hp := rich.{u} h1
  change (model.{u} 1 h1).θ 0 < uhat (model 1 h1) (belief 1) 0 1 at hp
  have ha : a < 1 := by
    by_contra! ha
    by_cases hb : b ≤ 1
    · exact hp.ne' (hr.2.1 hb ha).2
    · exact hp.asymm (hr.2.2 (lt_of_not_ge hb)).2
  have he := (hr.1 ha).1
  let G := model.{u} 1 h1
  let S := {m | ∃ y ∈ Set.Icc (0:ℝ) 1, ∃ j, G.θ 0 < G.θ j ∧ m = dataset G (y,j)}
  have hn : dataset G endType ∉ S := by
    rintro ⟨y,hy,j,hj,hx⟩
    have hz := congrFun hx ⟨0⟩
    fin_cases j <;> simp +decide [dataset,model,G,endType] at hj hz
  change mixed.{u} h1 endType Sᶜ = 0 at he
  rw [changed,mix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.dirac_apply,Set.indicator_of_mem (show dataset G endType ∈ Sᶜ from hn)] at he
  simp at he

-- Fix the universe for the platform’s closed contradiction check.
theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β),
    ∀ j : Fin J, ∃ zs zss : ℝ, zss < zs ∧ ∀ μ ∈ Set.Ioc (0 : ℝ) 1,
      (zs < μ →
        σ (μ, j) {m | ∃ μ' ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin J,
          G.θ j < G.θ k ∧ m = dataset G (μ', k)}ᶜ = 0 ∧ G.θ j < uhat G β j μ) ∧
      (zss ≤ μ → μ ≤ zs →
        σ (μ, j) = Measure.dirac (dataset G (μ, j)) ∧ uhat G β j μ = G.θ j) ∧
      (μ < zss →
        σ (μ, j) = Measure.dirac (dataset G (μ, j)) ∧ uhat G β j μ < G.θ j)) :=
  uniformCounterexample.{0}
