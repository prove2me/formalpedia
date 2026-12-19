-- Prove2me | solution 1 for IndependentInfoPricing.Main.orthant_relaxation
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:54.707338+00:00
-- url     : https://prove2.me/submissions/fff4ebcd-1188-48da-b43e-6ed519ebc1d9

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main
open Filter Topology

variable {ι : Type} [Fintype ι]

private def posCone (ι : Type) := {x : Values ι | ∀ i, 0 < x i}

private lemma strict_bound (W : Measure (Values ι)) [IsProbabilityMeasure W]
    (hW : ∀ᵐ x ∂W, x ∈ posCone ι) (m : DirectMechanism ι) (hm : ClassicalOn (posCone ι) m)
    {e : ℝ} (he : 0 < e) :
    revenue W m ≤ ENNReal.ofReal (1+e) * optClassical W +
      ENNReal.ofReal ((e+e^2) * Fintype.card ι) := by
  let T := {x : Values ι | ∀ i, 0 ≤ x i}
  let g (x : Values ι) : Values ι := fun i => (1+e)*x i + e^2
  have hg (x : Values ι) (hx : x ∈ T) : g x ∈ posCone ι := by
    intro i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx i)) (by positivity)
  have h0 : (0 : Values ι) ∈ T := fun _ => le_rfl
  let a (x : Values ι) := m.allocation (g x)
  let s (x : Values ι) := ∑ i, a x i
  let P (x : Values ι) := m.price (g x)
  let C := e^2 * s 0 - P 0
  let d : DirectMechanism ι := ⟨a, fun x => (P x - e^2 * s x + C)/(1+e)⟩
  have hd : 0 < 1 + e := by linarith
  have trans (x z : Values ι) : dot (g x) (m.allocation z) =
      (1+e) * dot x (m.allocation z) + e^2 * ∑ i, m.allocation z i := by
    simp only [dot, g, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : 0 ≤ C := by
    have hu := hm.2.2 _ (hg _ h0)
    rw [trans] at hu
    simpa [C,s,a,P,dot] using hu
  have heq (x z : Values ι) : (1+e) * (dot x (d.allocation z) - d.price z) =
      dot (g x) (m.allocation (g z)) - m.price (g z) - C := by
    rw [trans]
    simp only [d,a,s,P]
    field_simp
    ring
  have hic : AdditiveICOn T d := by
    intro x hx z hz
    apply le_of_mul_le_mul_left _ hd
    rw [heq,heq]
    exact sub_le_sub_right (hm.2.1 _ (hg _ hx) _ (hg _ hz)) _
  have hp0 : d.price 0 = 0 := by simp [d,C]
  have hc : ClassicalOn T d := by
    have hg' : Measurable (fun x : T => (⟨g x.val,hg x.val x.property⟩ : posCone ι)) := by
      apply Measurable.subtype_mk
      refine measurable_pi_lambda _ fun i => ?_
      exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_subtype_coe)).add measurable_const
    have ha : Measurable (fun x : T => a x.val) := hm.1.1.comp hg'
    have hp : Measurable (fun x : T => P x.val) := hm.1.2.1.comp hg'
    have hs : Measurable (fun x : T => s x.val) :=
      Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp ha
    refine ⟨⟨ha, ((hp.sub (measurable_const.mul hs)).add measurable_const).div_const _, ?_⟩, hic, ?_⟩
    · intro x hx
      refine ⟨?_, (hm.1.2.2 _ (hg _ hx)).2⟩
      have h := hic _ h0 _ hx
      rw [hp0] at h
      simpa [dot] using h
    · intro x hx
      refine le_trans ?_ (hic _ hx _ h0)
      rw [hp0, sub_zero, dot]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (((hm.1.2.2 _ (hg _ h0)).2 i).1)
  have hpt (x : Values ι) (hx : x ∈ posCone ι) :
      m.price x ≤ (1+e) * d.price x + (e+e^2) * Fintype.card ι := by
    have hx' : x ∈ T := fun i => (hx i).le
    have h1 := hm.2.1 x hx _ (hg _ hx')
    have h2 := hm.2.1 _ (hg _ hx') x hx
    rw [trans, trans] at h2
    have hsum : s x ≤ (Fintype.card ι:ℝ) := by
      have hle : (∑ i, a x i) ≤ ∑ _i : ι, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        ((hm.1.2.2 _ (hg _ hx')).2 i).2
      simpa [s] using hle
    have hdiff : m.price x ≤ P x + e * Fintype.card ι := by
      have hnn : 0 ≤ ∑ i, m.allocation x i := Finset.sum_nonneg fun i _ => ((hm.1.2.2 x hx).2 i).1
      apply le_of_mul_le_mul_left _ he
      change dot x (a x) - P x ≤ dot x (m.allocation x) - m.price x at h1
      change (1+e)*dot x (m.allocation x) + e^2*(∑ i,m.allocation x i) - m.price x ≤
        (1+e)*dot x (a x) + e^2*s x - P x at h2
      nlinarith only [h2, mul_le_mul_of_nonneg_left h1 hd.le, mul_nonneg (sq_nonneg e) hnn,
        mul_le_mul_of_nonneg_left hsum (sq_nonneg e)]
    change _ ≤ (1+e)*((P x-e^2*s x+C)/(1+e)) + _
    rw [mul_div_cancel₀ _ hd.ne']
    linarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg e)]
  have hb : revenue W d ≤ optClassical W := le_iSup_of_le d (le_iSup_of_le hc le_rfl)
  refine le_trans ?_ (add_le_add (mul_le_mul_right hb _) le_rfl)
  rw [revenue, revenue, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hn : 0 ≤ (e+e^2) * Fintype.card ι := by positivity
  apply le_trans (b := ∫⁻ x, ENNReal.ofReal (1+e) * ENNReal.ofReal (d.price x) +
    ENNReal.ofReal ((e+e^2)*Fintype.card ι) ∂W)
  · apply lintegral_mono_ae
    filter_upwards [hW] with x hx
    apply le_trans (ENNReal.ofReal_le_ofReal (hpt x hx))
    rw [ENNReal.ofReal_add (mul_nonneg hd.le (hc.1.2.2 x (fun i => (hx i).le)).1) hn,
      ENNReal.ofReal_mul hd.le]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

private lemma strict_to_closed (W : Measure (Values ι)) [IsProbabilityMeasure W]
    (hW : ∀ᵐ x ∂W, x ∈ posCone ι) (m : DirectMechanism ι) (hm : ClassicalOn (posCone ι) m) :
    revenue W m ≤ optClassical W := by
  have h1 : Tendsto (fun e : ℝ => ENNReal.ofReal (1+e)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : Continuous (fun e : ℝ => ENNReal.ofReal (1+e)) := ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    simpa using (h.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have h2 : Tendsto (fun e : ℝ => ENNReal.ofReal ((e+e^2)*Fintype.card ι)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Continuous (fun e : ℝ => ENNReal.ofReal ((e+e^2)*Fintype.card ι)) :=
      ENNReal.continuous_ofReal.comp (show Continuous (fun e : ℝ => (e+e^2)*Fintype.card ι) by fun_prop)
    simpa using (h.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have h := (ENNReal.Tendsto.mul_const (b := optClassical W) h1 (.inl one_ne_zero)).add h2
  rw [one_mul,add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with e he
  exact strict_bound W hW m hm he

private lemma dot_rev (v x : Values ι) : dot v (1-x) = (∑ i, v i) + dot (-v) x := by
  rw [dot, dot, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private lemma reflect_ok {T : Set (Values ι)} {m : DirectMechanism ι} (h : RelaxedOn T m) :
    RelaxedOn (reflectDomain T) (reflectMechanism m) := by
  let r : reflectDomain T → T := fun v => ⟨-v.val,v.property⟩
  have hr : Measurable r := measurable_subtype_coe.neg.subtype_mk
  refine ⟨⟨measurable_const.sub (h.1.1.comp hr), h.1.2.1.comp hr, ?_⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨hp, hx⟩ := h.1.2.2 (-v) hv
    refine ⟨hp, fun i => ?_⟩
    simp only [reflectMechanism, Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
    constructor <;> linarith [(hx i).1,(hx i).2]
  · intro v hv w hw
    simp only [reflectMechanism, dot_rev]
    linarith [h.2.1 (-v) hv (-w) hw]
  · intro v hv
    have hu := h.2.2 (-v) hv
    simp only [outside, Pi.neg_apply, Finset.sum_neg_distrib, max_le_iff] at hu
    simp only [outside, reflectMechanism, dot_rev, max_le_iff]
    constructor <;> linarith [hu.1, hu.2]

private lemma probability_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L : Set ℝ} (hl : D L ≠ 0) :
    IsProbabilityMeasure (conditionalLaw D L) := by
  constructor
  rw [conditionalLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hl (measure_ne_top D L)]

private lemma cond_scale (D : Measure ℝ) [IsProbabilityMeasure D] (A : Set ℝ) :
    D A • conditionalLaw D A = D.restrict A := by
  rw [conditionalLaw, smul_smul]
  by_cases h : D A = 0
  · rw [h,zero_mul,zero_smul,Measure.restrict_eq_zero.mpr h]
  rw [ENNReal.mul_inv_cancel h (measure_ne_top D A), one_smul]

private lemma reflect_prob (F : Marginals ι) (hf : ProbabilityMarginals F) :
    ProbabilityMarginals (reflectedMarginals F) := by
  intro i
  have := hf i
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private lemma reflect_law (F : Marginals ι) (hf : ProbabilityMarginals F) :
    productLaw (reflectedMarginals F) = Measure.map (fun v => -v) (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  exact (Measure.pi_map_pi (μ := F) (f := fun _ (x:ℝ) => -x) (fun i => by fun_prop)).symm

variable [DecidableEq ι]

private def joinOrth (S : Finset ι) (x : Values S) (y : Values {i // i ∉ S}) : Values ι :=
  fun i => if h : i ∈ S then x ⟨i,h⟩ else y ⟨i,h⟩

private lemma join_dot (S : Finset ι) (x : Values S) (y : Values {i // i ∉ S}) (a : Values ι) :
    dot (joinOrth S x y) a = dot x (fun i : S => a i) +
      ∑ i ∈ Finset.univ \ S, joinOrth S x y i * a i := by
  rw [dot, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  congr 1
  rw [Finset.sum_subtype S (p := fun i => i ∈ S) (by simp)]
  exact Finset.sum_congr rfl fun i _ => by simp [joinOrth,i.property]

private lemma slice_payment (S : Finset ι) (y : Values {i // i ∉ S}) (hy : ∀ i, y i < 0)
    (W : Measure (Values S)) [IsProbabilityMeasure W] (hW : ∀ᵐ x ∂W, x ∈ posCone S)
    (m : DirectMechanism ι) (hm : RelaxedOn (orthant S) m) :
    (∫⁻ x, ENNReal.ofReal (m.price (joinOrth S x y)) ∂W) ≤ optClassical W := by
  let j (x : Values S) := joinOrth S x y
  have hj (x : Values S) (hx : x ∈ posCone S) : j x ∈ orthant S := by
    intro i
    unfold j joinOrth
    by_cases h : i ∈ S
    · simp [h,hx ⟨i,h⟩]
    · simp [h,hy ⟨i,h⟩]
  let A (x : Values S) := m.allocation (j x)
  let B (x : Values S) := ∑ i ∈ Finset.univ \ S, j 0 i * A x i
  let d : DirectMechanism S := ⟨fun x i => A x i, fun x => m.price (j x) - B x⟩
  have hneg (x : Values S) (hx : x ∈ posCone S) : B x ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg ?_
      (((hm.1.2.2 _ (hj _ hx)).2 i).1)
    have he := (Finset.mem_sdiff.mp hi).2
    simpa [j,joinOrth,he] using (hy ⟨i,he⟩).le
  have util (x z : Values S) : dot x (d.allocation z) - d.price z =
      dot (j x) (m.allocation (j z)) - m.price (j z) := by
    have he : B z = ∑ i ∈ Finset.univ \ S, j x i * A z i := by
      exact Finset.sum_congr rfl fun i hi => by simp [j,joinOrth,(Finset.mem_sdiff.mp hi).2]
    simp only [d,he,A,j,join_dot]
    ring
  have hc : ClassicalOn (posCone S) d := by
    have hmeas : Measurable (fun x : posCone S => (⟨j x.val,hj _ x.property⟩ : orthant S)) := by
      apply Measurable.subtype_mk
      refine measurable_pi_lambda _ fun i => ?_
      unfold j joinOrth
      split_ifs with h
      · exact (measurable_pi_apply (⟨i,h⟩ : S)).comp measurable_subtype_coe
      · exact measurable_const
    have ha : Measurable (fun x : posCone S => A x.val) := hm.1.1.comp hmeas
    have hp : Measurable (fun x : posCone S => m.price (j x.val)) := hm.1.2.1.comp hmeas
    have hb : Measurable (fun x : posCone S => B x.val) := Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp ha)
    refine ⟨⟨measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp ha), hp.sub hb,
      fun x hx => ⟨sub_nonneg.mpr ((hneg x hx).trans (hm.1.2.2 _ (hj x hx)).1),
        fun i => (hm.1.2.2 _ (hj x hx)).2 i⟩⟩, ?_, ?_⟩
    · intro x hx z hz
      rw [util,util]
      exact hm.2.1 _ (hj _ hx) _ (hj _ hz)
    · intro x hx
      rw [util]
      exact (le_max_left _ _).trans (hm.2.2 _ (hj _ hx))
  refine le_trans ?_ (strict_to_closed W hW d hc)
  apply lintegral_mono_ae
  filter_upwards [hW] with x hx
  apply ENNReal.ofReal_le_ofReal
  change m.price (j x) ≤ m.price (j x) - B x
  linarith [hneg x hx]

private lemma pos_bound (S : Finset ι) (F : Marginals ι) (hF : ProbabilityMarginals F)
    (hp : ∀ i ∈ S, ∀ᵐ x ∂F i, 0 < x) (hn : ∀ i ∉ S, ∀ᵐ x ∂F i, x < 0)
    (m : DirectMechanism ι) (hm : RelaxedOn (orthant S) m) :
    revenue (productLaw F) m ≤ optClassical (productLaw (fun i : S => F i)) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let X := Measure.pi (fun i : S => F i)
  let Y := Measure.pi (fun i : {i // i ∉ S} => F i)
  have hX : ∀ᵐ x ∂X, x ∈ posCone S := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun j : S => F j) i).ae (hp i i.property)
  have hY : ∀ᵐ y ∂Y, ∀ i, y i < 0 := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun j : {i // i ∉ S} => F j) i).ae (hn i i.property)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)
  have mp : MeasurePreserving e.symm (X.prod Y) (Measure.pi F) := by
    convert (measurePreserving_piEquivPiSubtypeProd F (fun i => i ∈ S)).symm e using 1
    unfold X Y
    congr 2 <;> exact Subsingleton.elim _ _
  have mp' : MeasurePreserving Prod.swap (Y.prod X) (X.prod Y) := Measure.measurePreserving_swap
  have he : MeasurableEmbedding (@Prod.swap (Values {i // i ∉ S}) (Values S)) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [revenue,productLaw,← mp.lintegral_comp_emb e.symm.measurableEmbedding,
    ← mp'.lintegral_comp_emb he]
  apply le_trans (lintegral_prod_le _)
  apply le_trans (b := ∫⁻ _y, optClassical X ∂Y)
  · apply lintegral_mono_ae
    filter_upwards [hY] with y hy
    exact slice_payment S y hy X hX m hm
  rw [lintegral_const,measure_univ,mul_one]
  exact le_rfl

private def sideSet (S : Finset ι) (i : ι) : Set ℝ := if i ∈ S then Set.Ioi 0 else Set.Iio 0

private lemma sideMeas (S : Finset ι) (i : ι) : MeasurableSet (sideSet S i) := by
  unfold sideSet; split; exact measurableSet_Ioi; exact measurableSet_Iio

private lemma sign_eq (F : Marginals ι) (S : Finset ι) :
    signWeight F S = ∏ i, F i (sideSet S i) := by
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [sideSet,h]

private lemma sign_mem {v : Values ι} {S : Finset ι} (h : ∀ i, v i ∈ sideSet S i) (i : ι) :
    (i ∈ S → 0 < v i) ∧ (i ∉ S → v i < 0) := by
  constructor <;> intro hi <;> simpa [sideSet,hi] using h i

private def part (F : Marginals ι) (S : Finset ι) : Marginals ι :=
  fun i => conditionalLaw (F i) (sideSet S i)

private lemma orthant_eq (S : Finset ι) : orthant S = Set.univ.pi (sideSet S) := by
  ext v
  simp [orthant, Set.mem_pi, sideSet]
  exact forall_congr' fun i => by by_cases h : i ∈ S <;> simp [h]

private lemma orthant_m (S : Finset ι) : MeasurableSet (orthant S) := by
  rw [orthant_eq]
  exact MeasurableSet.pi (Set.to_countable _) fun i _ => sideMeas S i

private lemma law_eq (F : Marginals ι) (S : Finset ι) : orthantLaw F S = productLaw (part F S) := by
  unfold orthantLaw
  congr 1
  funext i
  by_cases h : i ∈ S
  · simp [h,part,sideSet,positiveBranch]
  · simp only [if_neg h,part,sideSet,negativeBranch]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

private lemma part_support (F : Marginals ι) (S : Finset ι) (i : ι) :
    ∀ᵐ x ∂part F S i, x ∈ sideSet S i := by
  rw [ae_iff, part, conditionalLaw, Measure.smul_apply]
  change _ • ((F i).restrict (sideSet S i)) (sideSet S i)ᶜ = 0
  rw [Measure.restrict_apply (sideMeas S i).compl]
  simp

private lemma part_probability (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) : ProbabilityMarginals (part F S) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  rw [sign_eq] at hs
  exact fun i => probability_cond (Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _))

private lemma restricted_law (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) :
    (productLaw F).restrict (orthant S) = signWeight F S • orthantLaw F S := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have : ∀ i, IsProbabilityMeasure (part F S i) := part_probability F hF S hs
  rw [law_eq,orthant_eq,productLaw,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro B hB
  rw [Measure.smul_apply,smul_eq_mul,productLaw,Measure.pi_pi,sign_eq,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    change (F i (sideSet S i) • conditionalLaw (F i) (sideSet S i)) (B i) = _
    rw [cond_scale]

private lemma bound_orth (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) :
    optRelOn (orthant S) (orthantLaw F S) ≤ min (positiveClassical F S) (negativeClassical F S) := by
  let G := part F S
  let T := Finset.univ \ S
  have hG : ProbabilityMarginals G := part_probability F hF S hs
  have hp (i : ι) (hi : i ∈ S) : ∀ᵐ x ∂G i, 0 < x := by
    simpa only [sideSet, if_pos hi, Set.mem_Ioi] using part_support F S i
  have hn (i : ι) (hi : i ∉ S) : ∀ᵐ x ∂G i, x < 0 := by
    simpa only [sideSet, if_neg hi, Set.mem_Iio] using part_support F S i
  rw [law_eq]
  refine iSup_le fun m => iSup_le fun hm => le_min ?_ ?_
  · have he : (fun i : S => G i) = (fun i : S => positiveBranch (F i)) := by
      funext i; simp [G,part,sideSet,i.property,positiveBranch]
    have h := pos_bound S G hG hp hn m hm
    rw [he] at h; exact h
  have ht : reflectDomain (orthant S) = orthant T := by
    ext v
    change (∀ i, if i ∈ S then 0 < (-v) i else (-v) i < 0) ↔
      (∀ i, if i ∈ T then 0 < v i else v i < 0)
    exact forall_congr' fun i => by by_cases hi : i ∈ S <;> simp [T,hi]
  have hm' := reflect_ok hm
  rw [ht] at hm'
  have hp' (i : ι) (hi : i ∈ T) : ∀ᵐ x ∂reflectedMarginals G i, 0 < x := by
    rw [reflectedMarginals,ae_map_iff (by fun_prop) measurableSet_Ioi]
    simpa using hn i (Finset.mem_sdiff.mp hi).2
  have hn' (i : ι) (hi : i ∉ T) : ∀ᵐ x ∂reflectedMarginals G i, x < 0 := by
    rw [reflectedMarginals,ae_map_iff (by fun_prop) measurableSet_Iio]
    simpa using hp i (by simpa [T] using hi)
  have h := pos_bound T (reflectedMarginals G) (reflect_prob G hG) hp' hn' _ hm'
  have he : (fun i : T => reflectedMarginals G i) = (fun i : T => negativeBranch (F i)) := by
    funext i; simp [reflectedMarginals,G,part,sideSet,negativeBranch,(Finset.mem_sdiff.mp i.property).2]
  rw [he,reflect_law G hG,revenue,measurableEmbedding_neg.lintegral_map] at h
  simp only [reflectMechanism, neg_neg] at h
  exact h

private lemma global_le_orth {F : Marginals ι} {S : Finset ι} {m : DirectMechanism ι}
    (hm : RelaxedOn Set.univ m) : revenue (orthantLaw F S) m ≤ optRelOn (orthant S) (orthantLaw F S) := by
  have em : Measurable (fun x : orthant S => (⟨x.val,Set.mem_univ _⟩ : (Set.univ : Set (Values ι)))) :=
    measurable_subtype_coe.subtype_mk
  have h : RelaxedOn (orthant S) m := ⟨⟨hm.1.1.comp em,hm.1.2.1.comp em,
    fun v _ => hm.1.2.2 v (Set.mem_univ _)⟩,fun v _ w _ => hm.2.1 v (Set.mem_univ _) w (Set.mem_univ _),
    fun v _ => hm.2.2 v (Set.mem_univ _)⟩
  exact le_iSup_of_le m (le_iSup_of_le h le_rfl)

private lemma mass_orth (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι) :
    productLaw F (orthant S) = signWeight F S := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  rw [orthant_eq,productLaw,Measure.pi_pi,sign_eq]

theorem solution {Q : ℕ} (F : Marginals (Fin Q))
    (hF : ProbabilityMarginals F) (hz : ∀ i, F i {0} = 0) :
    (∀ S : Finset (Fin Q), signWeight F S ≠ 0 →
      optRelOn (orthant S) (orthantLaw F S) ≤ min (positiveClassical F S) (negativeClassical F S)) ∧
    optRel (productLaw F) ≤ signExpectation F (fun S => min (positiveClassical F S) (negativeClassical F S)) ∧
    (∀ S : Finset (Fin Q), signWeight F S = 1 →
      optRel (productLaw F) ≤ min (positiveClassical F S) (negativeClassical F S)) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have : IsProbabilityMeasure (productLaw F) := by unfold productLaw; infer_instance
  refine ⟨bound_orth F hF, ?_, ?_⟩
  · refine iSup_le fun m => iSup_le fun hm => ?_
    have hd : (↑(Finset.univ : Finset (Finset (Fin Q))) : Set (Finset (Fin Q))).PairwiseDisjoint orthant := by
      intro S _ T _ hne
      apply Set.disjoint_left.mpr
      intro v hs ht
      apply hne
      ext i
      have hx := hs i
      have hy := ht i
      by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [a,b] at hx hy ⊢ <;> linarith
    have hall : ∀ᵐ v ∂productLaw F, v ∈ ⋃ S ∈ (Finset.univ : Finset (Finset (Fin Q))), orthant S := by
      have hae : ∀ᵐ v ∂Measure.pi F, ∀ i, v i ≠ 0 := ae_all_iff.mpr fun i =>
        (Measure.quasiMeasurePreserving_eval F i).ae (show ∀ᵐ x ∂F i, x ≠ 0 by simpa [ae_iff] using hz i)
      filter_upwards [hae] with v hv
      refine Set.mem_iUnion₂.mpr ⟨Finset.univ.filter (fun i => 0 < v i),Finset.mem_univ _,?_⟩
      intro i
      rcases lt_or_gt_of_ne (hv i) with h | h
      · simp [h,h.not_gt]
      · simp [h]
    rw [revenue, ← Measure.restrict_eq_self_of_ae_mem hall, lintegral_biUnion_finset hd
      (fun S _ => orthant_m S),signExpectation,Finset.powerset_univ]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hs : signWeight F S = 0
    · rw [Measure.restrict_eq_zero.mpr ((mass_orth F hF S).trans hs),lintegral_zero_measure]
      exact bot_le
    rw [restricted_law F hF S hs, lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_right ((global_le_orth hm).trans (bound_orth F hF S hs)) _
  intro S hs
  have hall : ∀ᵐ v ∂productLaw F, v ∈ orthant S := mem_ae_iff.mpr
    ((prob_compl_eq_zero_iff (orthant_m S)).mpr ((mass_orth F hF S).trans hs))
  have hn : signWeight F S ≠ 0 := by rw [hs]; exact one_ne_zero
  have he := restricted_law F hF S hn
  rw [Measure.restrict_eq_self_of_ae_mem hall,hs,one_smul] at he
  rw [he]
  exact iSup_le fun m => iSup_le fun hm => (global_le_orth hm).trans (bound_orth F hF S hn)
