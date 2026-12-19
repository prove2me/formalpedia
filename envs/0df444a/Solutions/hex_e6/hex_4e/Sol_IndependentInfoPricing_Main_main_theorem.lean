-- Prove2me | solution 1 for IndependentInfoPricing.Main.main_theorem
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:47:21.12348+00:00
-- url     : https://prove2.me/submissions/9fac147f-2606-4459-8739-07cd738ea620

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis
import Definitions.hex_31.hex_3a.Def_IndependentInfoPricing_Main_Diagonal

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main
open Filter Topology

section
section
section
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

private lemma orth_relax {Q : ℕ} (F : Marginals (Fin Q))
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


end

section
private abbrev Grid := {q : ℚ // 0 ≤ q}

private def priceStep (p : ℝ → ℝ) (c : ℝ) (q : Grid) : ℝ → ℝ≥0∞ :=
  (Set.Ici ((q.val:ℝ)/c)).indicator (fun _ => ENNReal.ofReal (p q.val))

private def gridMax (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) (x : ℝ) : ℝ≥0∞ :=
  U.sup fun q => priceStep p c q x

private lemma grid_meas (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) : Measurable (gridMax p c U) := by
  induction U using Finset.induction_on with
  | empty => unfold gridMax; simp only [Finset.sup_empty]; exact measurable_const
  | @insert q U h ih =>
    have hm : Measurable (priceStep p c q) := measurable_const.indicator measurableSet_Ici
    unfold gridMax; simp only [Finset.sup_insert]
    exact hm.sup ih

private lemma one_good (D : Measure ℝ) (hn : ∀ᵐ x ∂D, 0 ≤ x)
    (a p : ℝ → ℝ) (ha : ∀ x : ℝ, 0 ≤ x → a x ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ x : ℝ, 0 ≤ x → p x ≤ x*a x)
    (hic : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → x*a y - p y ≤ x*a x - p x) :
    (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ scalarRevenue D := by
  have hmono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : a x ≤ a y ∧ p x ≤ p y := by
    have h1 := hic x hx y (hx.trans h)
    have h2 := hic y (hx.trans h) x hx
    have he : a x ≤ a y := by
      rcases h.eq_or_lt with rfl | ht
      · exact le_rfl
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ht); linarith
    exact ⟨he, by linarith [mul_le_mul_of_nonneg_left he hx]⟩
  have aux (c : ℝ) (hc : 1 < c) : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤
      ENNReal.ofReal c * scalarRevenue D := by
    have hc0 : 0 < c := by linarith
    let R := ENNReal.ofReal c * scalarRevenue D
    have nonneg (q : Grid) : (0:ℝ) ≤ q.val := by exact_mod_cast q.property
    have bound (U : Finset Grid) (b : ℝ) (hb : 0 ≤ b) (hu : ∀ q ∈ U, a q.val ≤ b) :
        (∫⁻ x, gridMax p c U x ∂D) ≤ ENNReal.ofReal b * R := by
      induction U using Finset.induction_on_max generalizing b with
      | empty => simp [gridMax]
      | insert u U hlt ih =>
        have hu0 := nonneg u
        have hm (q : Grid) (hq : q ∈ U) : (q.val:ℝ) < u.val := by exact_mod_cast (hlt q hq : q.val < u.val)
        have pre : ∃ z : ℝ, 0 ≤ z ∧ z ≤ a u.val ∧ (∀ q ∈ U, a q.val ≤ z) ∧
            ∀ x ∈ Set.Ici ((u.val:ℝ)/c), ENNReal.ofReal (p u.val) ≤ gridMax p c U x +
              ENNReal.ofReal ((u.val:ℝ) * (a u.val - z)) := by
          by_cases he : U.Nonempty
          · obtain ⟨q,hq,hqmax⟩ := U.exists_max_image (fun q => a q.val) he
            refine ⟨a q.val,(ha _ (nonneg q)).1,(hmono (nonneg q) (hm q hq).le).1,hqmax,?_⟩
            intro x hx
            have hs : ENNReal.ofReal (p q.val) ≤ gridMax p c U x := by
              apply le_trans _ (Finset.le_sup (f := fun i => priceStep p c i x) hq)
              rw [priceStep,Set.indicator_of_mem (show x ∈ Set.Ici ((q.val:ℝ)/c) from
                (div_le_div_of_nonneg_right (hm q hq).le hc0.le).trans hx)]
            exact le_trans (ENNReal.ofReal_le_ofReal (show p u.val ≤ p q.val +
              (u.val:ℝ) * (a u.val - a q.val) by linarith [hic _ hu0 _ (nonneg q)]))
              (ENNReal.ofReal_add_le.trans (add_le_add hs le_rfl))
          · rw [Finset.not_nonempty_iff_eq_empty.mp he]
            refine ⟨0,le_rfl,(ha _ hu0).1,by simp,fun x _ => ?_⟩
            rw [sub_zero]
            exact le_add_left (ENNReal.ofReal_le_ofReal (hir _ hu0))
        obtain ⟨z,hz,hza,hzu,hp⟩ := pre
        let r := (u.val:ℝ)/c
        let d := a u.val-z
        have hd : 0 ≤ d := sub_nonneg.mpr hza
        let val := ENNReal.ofReal ((u.val:ℝ) * d)
        have hstep : (∫⁻ x, gridMax p c (insert u U) x ∂D) ≤
            ∫⁻ x, gridMax p c U x + (Set.Ici r).indicator (fun _ => val) x ∂D := by
          apply lintegral_mono
          intro x
          simp only [gridMax,Finset.sup_insert]
          refine sup_le ?_ (le_add_right le_rfl)
          by_cases hx : x ∈ Set.Ici r
          · rw [priceStep,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
            exact hp x hx
          · rw [priceStep,Set.indicator_of_notMem hx]; exact bot_le
        rw [lintegral_add_left (grid_meas p c U),lintegral_indicator_const measurableSet_Ici] at hstep
        have hinc : val * D (Set.Ici r) ≤ ENNReal.ofReal d * R := by
          have hid : (u.val:ℝ) * d = d * (c*r) := by unfold r; field_simp
          unfold val R
          rw [hid, ENNReal.ofReal_mul hd, ENNReal.ofReal_mul hc0.le, mul_assoc, mul_assoc]
          apply mul_le_mul_right; apply mul_le_mul_right
          exact le_iSup_of_le r (le_iSup_of_le (div_nonneg hu0 hc0.le) le_rfl)
        refine hstep.trans ((add_le_add (ih z hz hzu) hinc).trans ?_)
        rw [← add_mul,← ENNReal.ofReal_add hz hd]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold d; linarith [hu u (Finset.mem_insert_self _ _)])) _
    have hdom : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ ∫⁻ x, ⨆ U : Finset Grid, gridMax p c U x ∂D := by
      apply lintegral_mono_ae
      filter_upwards [hn] with x hx
      rcases hx.eq_or_lt with h | h
      · subst x
        rw [ENNReal.ofReal_of_nonpos (by simpa using hir 0 le_rfl)]; exact bot_le
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x*c by nlinarith)
      let t : Grid := ⟨q, by exact_mod_cast (h.trans hq).le⟩
      refine le_iSup_of_le ({t} : Finset Grid) ?_
      rw [gridMax,Finset.sup_singleton,priceStep,Set.indicator_of_mem
        (show x ∈ Set.Ici ((t.val:ℝ)/c) from (div_le_iff₀ hc0).mpr hq'.le)]
      exact ENNReal.ofReal_le_ofReal (hmono h.le hq.le).2
    have hdir : Directed (· ≤ ·) (gridMax p c) := fun U V => ⟨U ∪ V,
      fun x => Finset.sup_mono Finset.subset_union_left,fun x => Finset.sup_mono Finset.subset_union_right⟩
    rw [lintegral_iSup_directed (fun U => (grid_meas p c U).aemeasurable) hdir] at hdom
    exact hdom.trans (iSup_le fun U => by simpa [R] using bound U 1 zero_le_one (fun q _ => (ha _ (nonneg q)).2))
  have hlim : Tendsto ENNReal.ofReal (𝓝[>] (1:ℝ)) (𝓝 1) := by
    simpa using (ENNReal.continuous_ofReal.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
  have h := ENNReal.Tendsto.mul_const (b:=scalarRevenue D) hlim (.inl one_ne_zero)
  rw [one_mul] at h
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact aux c hc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma resample (W : Marginals ι) (hW : ProbabilityMarginals W) (i : ι) :
    MeasurePreserving (fun p : Values ι × ℝ => Function.update p.1 i p.2)
      ((Measure.pi W).prod (W i)) (Measure.pi W) := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW
  have hm : Measurable (fun p : Values ι × ℝ => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i <;> simp [Function.update_apply,h] <;> fun_prop
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro A hA
  let B (j : ι) := if j = i then Set.univ else A j
  have he : (fun p : Values ι × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi A =
      (Set.univ.pi B) ×ˢ (A i) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases hj : j = i
      · simp [B,hj]
      simpa [B,hj,Function.update_of_ne hj] using h j
    · rintro ⟨h,h'⟩ j
      by_cases hj : j = i
      · subst j; simpa using h'
      simpa [B,hj,Function.update_of_ne hj] using h j
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun j _ => hA j)), he,
    Measure.prod_prod,Measure.pi_pi,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => W j (A j)) (Finset.mem_univ i),
    show W i (B i) = 1 by simp [B], mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [B,(Finset.mem_erase.mp hj).1]

private lemma nn_ae (W : Marginals ι) (hW : nonnegativeLaws W) :
    ∀ᵐ v ∂Measure.pi W, ∀ i, 0 ≤ v i := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  exact ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval W i).ae
    (show ∀ᵐ x ∂W i, 0 ≤ x by simpa [ae_iff,Set.Iio] using hW.2 i)

private def clipped (v : Values ι) : Values ι := fun j => max (v j) 0

private lemma clip_eq {v : Values ι} (hv : ∀ j, 0 ≤ v j) : clipped v = v :=
  funext fun j => max_eq_left (hv j)

private def netCharge (m : DirectMechanism ι) (i : ι) (v : Values ι) : ℝ :=
  m.price (clipped v) - ∑ j ∈ Finset.univ.erase i, v j * m.allocation (clipped v) j

private lemma residual_meas (i : ι) (m : DirectMechanism ι)
    (hm : ClassicalOn {v | ∀ j, 0 ≤ v j} m) :
    Measurable (fun v : Values ι => ENNReal.ofReal (netCharge m i v)) := by
  have hg : Measurable (fun v : Values ι => ENNReal.ofReal (netCharge m i v)) := by
    have hc : Measurable (fun v : Values ι => (⟨clipped v,fun j => le_max_right _ _⟩ :
        {v : Values ι | ∀ j, 0 ≤ v j})) := by
      apply Measurable.subtype_mk
      exact measurable_pi_lambda _ fun j => (measurable_pi_apply _).max measurable_const
    have hp : Measurable (fun v => m.price (clipped v)) := hm.1.2.1.comp hc
    have ha : Measurable (fun v => m.allocation (clipped v)) := hm.1.1.comp hc
    exact (hp.sub (Finset.measurable_fun_sum _ (fun j _ => (measurable_pi_apply j).mul
      ((measurable_pi_apply j).comp ha)))).ennreal_ofReal
  exact hg

private lemma residual_bound (W : Marginals ι) (hW : nonnegativeLaws W) (i : ι)
    (m : DirectMechanism ι) (hm : ClassicalOn {v | ∀ j, 0 ≤ v j} m) :
    (∫⁻ v, ENNReal.ofReal (netCharge m i v) ∂Measure.pi W) ≤ scalarRevenue (W i) := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  have hg := residual_meas i m hm
  rw [← (resample W hW.1 i).lintegral_comp hg]
  apply le_trans (lintegral_prod_le _)
  apply le_trans (b := ∫⁻ _v, scalarRevenue (W i) ∂Measure.pi W)
  · apply lintegral_mono_ae
    filter_upwards [nn_ae W hW] with v hv
    let V := Function.update v i
    let a (x : ℝ) := m.allocation (V x) i
    let p (x : ℝ) := netCharge m i (V x)
    have hV (x : ℝ) (hx : 0 ≤ x) : ∀ j, 0 ≤ V x j := by
      intro j
      by_cases he : j = i
      · simpa [V,he] using hx
      simpa [V,he] using hv j
    have heq (x y : ℝ) (hy : 0 ≤ y) : x*a y - p y = dot (V x) (m.allocation (V y)) - m.price (V y) := by
      rw [dot, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), show V x i = x from Function.update_self _ _ _]
      have h : (∑ j ∈ Finset.univ.erase i, V x j * m.allocation (V y) j) =
          ∑ j ∈ Finset.univ.erase i, V y j * m.allocation (V y) j := by
        exact Finset.sum_congr rfl fun j hj => by simp [V,(Finset.mem_erase.mp hj).1]
      rw [h]
      unfold a p netCharge
      rw [clip_eq (hV y hy)]; ring
    refine one_good (W i) (by simpa [ae_iff, Set.Iio] using hW.2 i) a p
      (fun x hx => (hm.1.2.2 _ (hV x hx)).2 i) ?_ ?_
    · intro x hx
      exact sub_nonneg.mp ((heq x x hx).symm ▸ hm.2.2 _ (hV x hx))
    · intro x hx y hy
      rw [heq x y hy,heq x x hx]
      exact hm.2.1 _ (hV x hx) _ (hV y hy)
  rw [lintegral_const,measure_univ,mul_one]

private def secondary (i : ι) (t : ℝ) (v : Values ι) : ℝ≥0∞ := by
  classical
  exact if t < v i ∧ ∃ j, j ≠ i ∧ v i ≤ v j then ENNReal.ofReal (v i) else 0

private lemma secondary_meas (i : ι) (t : ℝ) : Measurable (secondary i t) := by
  classical
  have hm : Measurable (secondary i t) := by
    unfold secondary
    apply Measurable.ite _ (by fun_prop) measurable_const
    have hex : MeasurableSet {v : Values ι | ∃ j, j ≠ i ∧ v i ≤ v j} := by
      rw [Set.setOf_exists]
      refine MeasurableSet.iUnion fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      simpa [hj] using measurableSet_le (measurable_pi_apply (X := fun _ : ι => ℝ) i) (measurable_pi_apply j)
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter hex
  exact hm

private lemma secondary_bound (W : Marginals ι) (hW : nonnegativeLaws W) (i : ι)
    (t : ℝ) (ht : 0 < t) : (∫⁻ v, secondary i t v ∂Measure.pi W) ≤
    tailProbability (W i) t * ∑ j, scalarRevenue (W j) := by
  classical
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  have hm := secondary_meas i t
  have he := (resample W hW.1 i).comp (Measure.measurePreserving_swap
    (μ:=W i) (ν:=Measure.pi W))
  rw [← he.lintegral_comp hm,tailProbability,mul_comm,← lintegral_indicator_const measurableSet_Ioi]
  apply le_trans (lintegral_prod_le _)
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Set.Ioi t
  case neg =>
    have ht' : ¬ t < x := hx
    simp [secondary,ht',Function.comp_def]
  rw [Set.indicator_of_mem hx]
  let f (j : ι) (v : Values ι) := (Set.Ici x).indicator (fun _ => ENNReal.ofReal x) (v j)
  have hf (j : ι) : Measurable (f j) := (measurable_const.indicator measurableSet_Ici).comp (measurable_pi_apply j)
  apply le_trans (b := ∫⁻ v, ∑ j, f j v ∂Measure.pi W)
  · apply lintegral_mono
    intro v
    change secondary i t (Function.update v i x) ≤ _
    rw [secondary]
    split_ifs with h
    · obtain ⟨j,hj,hjx⟩ := h.2
      rw [Function.update_self,Function.update_of_ne hj] at hjx
      apply le_trans _ (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ j))
      unfold f
      rw [Function.update_self,Set.indicator_of_mem (show v j ∈ Set.Ici x from hjx)]
    exact bot_le
  rw [lintegral_finsetSum _ (f:=f) (fun j _ => hf j)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp : (∫⁻ v, f j v ∂Measure.pi W) = ENNReal.ofReal x * W j (Set.Ici x) :=
    ((measurePreserving_eval W j).lintegral_comp (measurable_const.indicator measurableSet_Ici)).trans
      (lintegral_indicator_const measurableSet_Ici _)
  rw [hp]
  exact le_iSup_of_le x (le_iSup_of_le (ht.trans hx).le le_rfl)

private def corePart (t : ℝ) (x : ℝ) := ENNReal.ofReal (if x ≤ t then x else 0)

private lemma pay_bound (m : DirectMechanism ι) (hm : ClassicalOn {v | ∀ j, 0 ≤ v j} m)
    (v : Values ι) (hv : ∀ i, 0 ≤ v i) (t : ℝ) :
    ENNReal.ofReal (m.price v) ≤ (∑ i, ENNReal.ofReal (netCharge m i v)) +
      ((∑ i, corePart t (v i)) + ∑ i, secondary i t v) := by
  classical
  by_cases hn : Nonempty ι
  case neg =>
    have : IsEmpty ι := not_nonempty_iff.mp hn
    have h := hm.2.2 _ hv
    simp [dot] at h
    rw [ENNReal.ofReal_of_nonpos h]; exact bot_le
  obtain ⟨i,_,hmax⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  have hcost : m.price v ≤ netCharge m i v + ∑ j ∈ Finset.univ.erase i, v j := by
    rw [netCharge,clip_eq hv]
    have hle : (∑ j ∈ Finset.univ.erase i, v j * m.allocation v j) ≤ ∑ j ∈ Finset.univ.erase i, v j :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hv j) ((hm.1.2.2 _ hv).2 j).2
    linarith
  refine (ENNReal.ofReal_le_ofReal hcost).trans (ENNReal.ofReal_add_le.trans (add_le_add
    (Finset.single_le_sum (f := fun j => ENNReal.ofReal (netCharge m j v)) (fun _ _ => bot_le) (Finset.mem_univ i)) ?_))
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hv j),← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.erase_subset i _))
  refine Finset.sum_le_sum fun j hj => ?_
  rcases le_or_gt (v j) t with h | h
  · exact le_add_right (by simp [corePart,h])
  · exact le_add_left (by rw [secondary, if_pos ⟨h,i,(Finset.mem_erase.mp hj).1.symm,hmax j (Finset.mem_univ _)⟩])

private lemma core_upper (W : Marginals ι) (hW : nonnegativeLaws W) (t : ℝ) (ht : 0 < t) :
    optClassical (productLaw W) ≤
      (∑ i, coreMean (W i) t) + (1 + ∑ i, tailProbability (W i) t) * ∑ i, scalarRevenue (W i) := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  refine iSup_le fun m => iSup_le fun hm => ?_
  let A (i : ι) (v : Values ι) := ENNReal.ofReal (netCharge m i v)
  let B (i : ι) (v : Values ι) := corePart t (v i)
  have ha (i : ι) : Measurable (A i) := residual_meas i m hm
  have hc : Measurable (corePart t) :=
    (Measurable.ite measurableSet_Iic measurable_id measurable_const).ennreal_ofReal
  have hb (i : ι) : Measurable (B i) := hc.comp (measurable_pi_apply i)
  have hle : revenue (productLaw W) m ≤ ∫⁻ v, (∑ i, A i v) +
      ((∑ i, B i v) + ∑ i, secondary i t v) ∂Measure.pi W :=
    lintegral_mono_ae ((nn_ae W hW).mono fun v hv => pay_bound m hm v hv t)
  rw [lintegral_add_left (Finset.measurable_fun_sum _ (fun i _ => ha i)),
    lintegral_add_left (Finset.measurable_fun_sum _ (fun i _ => hb i)),
    lintegral_finsetSum _ (f:=A) (fun i _ => ha i), lintegral_finsetSum _ (f:=B) (fun i _ => hb i),
    lintegral_finsetSum _ (f:=fun i => secondary i t) (fun i _ => secondary_meas i t)] at hle
  rw [add_mul,one_mul, add_left_comm, Finset.sum_mul]
  exact hle.trans (add_le_add (Finset.sum_le_sum fun i _ => residual_bound W hW i m hm)
    (add_le_add (Finset.sum_le_sum fun i _ => ((measurePreserving_eval W i).lintegral_comp hc).le)
      (Finset.sum_le_sum fun i _ => secondary_bound W hW i t ht)))

private lemma side_controls (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) :
    nonnegativeLaws (fun i : S => positiveBranch (F i)) ∧
    nonnegativeLaws (fun i : (Finset.univ \ S : Finset ι) => negativeBranch (F i)) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  unfold signWeight at hs
  have hw := Finset.prod_ne_zero_iff.mp hs
  have pos (i : S) : F i (Set.Ioi 0) ≠ 0 := by simpa [i.property] using hw i.val (Finset.mem_univ _)
  have neg (i : (Finset.univ \ S : Finset ι)) : F i (Set.Iio 0) ≠ 0 := by
    simpa [(Finset.mem_sdiff.mp i.property).2] using hw i.val (Finset.mem_univ _)
  refine ⟨⟨fun i => probability_cond (pos i), ?_⟩,⟨?_, ?_⟩⟩
  · intro i
    have he : Set.Iio (0:ℝ) ∩ Set.Ioi 0 = ∅ := by ext; simp; grind
    change positiveBranch (F i) (Set.Iio 0) = 0
    rw [positiveBranch,conditionalLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Iio,he]
    simp
  · intro i
    have := probability_cond (neg i)
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  · intro i
    have he : Set.Ioi (0:ℝ) ∩ Set.Iio 0 = ∅ := by ext; simp; grind
    change negativeBranch (F i) (Set.Iio 0) = 0
    rw [negativeBranch,Measure.map_apply (by fun_prop) measurableSet_Iio,
      show (fun x : ℝ => -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext; simp,
      conditionalLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioi,he]
    simp

private lemma distribute {x y a b u v A B : ℝ≥0∞} (hx : x ≤ u + A*a) (hy : y ≤ v+B*b)
    (ha : 1 ≤ A) (hb : 1 ≤ B) :
    min x y ≤ u + A*min a v + A*B*min a b := by
  rcases le_total a v with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_add_right hx)
  rw [min_eq_right h]
  rcases le_total a b with he | he
  · rw [min_eq_left he]
    apply (min_le_left _ _).trans
    apply hx.trans
    exact add_le_add (le_add_right le_rfl) (mul_le_mul_left (show A ≤ A*B from (mul_one A).ge.trans (mul_le_mul_right hb A)) _)
  rw [min_eq_right he]
  apply (min_le_right _ _).trans
  apply hy.trans
  exact add_le_add (le_add_left (by simpa only [one_mul] using mul_le_mul_left ha _)) (mul_le_mul_left (by simpa only [one_mul] using mul_le_mul_left ha _) _)

private lemma conditional_control (F : Marginals ι) (hF : ProbabilityMarginals F)
    (Θ t : ℝ) (hΘ : 0 < Θ) (ht : 0 < t) (S : Finset ι) (hS : signWeight F S ≠ 0) :
    min (positiveClassical F S) (negativeClassical F S) ≤
      uPlus F Θ S + (1 + tailsPlus F Θ S) * phiMinus F t S +
      (1 + tailsPlus F Θ S) * (1 + tailsMinus F t S) * phi F S := by
  obtain ⟨hp,hn⟩ := side_controls F hF S hS
  have p := core_upper _ hp Θ hΘ
  have n := core_upper _ hn t ht
  unfold uPlus tailsPlus tailsMinus phiMinus phi aBar bBar uMinus positiveClassical negativeClassical
  simp only [branchRevenue, Bool.false_eq_true, ↓reduceIte]
  have sumU (T : Finset ι) (f : ι → ℝ≥0∞) : (∑ i ∈ T, f i) = ∑ i : T, f i :=
    Finset.sum_subtype T (p:=fun i => i ∈ T) (by simp) f
  rw [sumU S,sumU S,sumU S, sumU (Finset.univ \ S),sumU (Finset.univ \ S),sumU (Finset.univ \ S)]
  exact distribute p n (le_add_right le_rfl) (le_add_right le_rfl)


end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def wt (a : ι → ℝ) (S : Finset ι) := ∏ i, if i ∈ S then a i else 1-a i

private lemma wt_nonneg {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) :
    0 ≤ wt a S := Finset.prod_nonneg fun i _ => by
  split
  · exact (ha i).1
  · exact sub_nonneg.mpr (ha i).2

private lemma cube_eq (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a F = ∑ S, wt a S * F S := by
  rw [cubeExpectation, Finset.powerset_univ]; rfl

private lemma cube_one (a : ι → ℝ) : cubeExpectation a (fun _ => 1) = 1 := by
  have h : (∏ i, (a i + (1-a i))) = 1 := by simp
  rw [Finset.prod_add] at h
  rw [cubeExpectation]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_one, Finset.prod_ite]
  have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [h1, h2]

private lemma split_cube (a : ι → ℝ) (F : Finset ι → ℝ) (i : ι) :
    cubeExpectation a F = ∑ S : Finset ι with i ∉ S,
      (∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j) *
        (a i * F (insert i S) + (1 - a i) * F S) := by
  rw [cube_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun S => i ∈ S)]
  have eq : (∑ S : Finset ι with i ∈ S, wt a S * F S) =
      ∑ S : Finset ι with i ∉ S, wt a (insert i S) * F (insert i S) := by
    refine Finset.sum_bij' (fun S _ => S.erase i) (fun S _ => insert i S)
      (by simp) (by simp) ?_ ?_ ?_
    · exact fun S hS => Finset.insert_erase (Finset.mem_filter.mp hS).2
    · exact fun S hS => Finset.erase_insert (Finset.mem_filter.mp hS).2
    · intro S hS
      rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
  rw [eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hnot := (Finset.mem_filter.mp hS).2
  unfold wt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul (Finset.univ : Finset ι) (fun j => if j ∈ S then a j else 1 - a j)
      (Finset.mem_univ i), if_pos (Finset.mem_insert_self _ _), if_neg hnot]
  have he : (∏ j ∈ Finset.univ.erase i, if j ∈ insert i S then a j else 1 - a j) =
      ∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  ring

private lemma complement_cube (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation (fun i => 1 - a i) (fun S => F Sᶜ) = cubeExpectation a F := by
  rw [cube_eq, cube_eq]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro S _
  congr 1
  unfold wt
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

private lemma sum_drop (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) (S : Finset ι)
    (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ S, b i * (φ S - φ (S.erase i))) ≤ φ S := by
  have telescope (T : Finset ι) (ht : T ⊆ S) :
      (∑ i ∈ T, (φ S - φ (S.erase i))) ≤ φ S - φ (S \ T) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have hsub := Finset.insert_subset_iff.mp ht
      have hu : S.erase i ∪ (S \ T) = S := by
        ext j
        by_cases hji : j = i
        · simp [hji, hi]
        · simp [hji]; tauto
      have hn : S.erase i ∩ (S \ T) = S \ insert i T := by
        ext j; simp; tauto
      have h := hs (S.erase i) (S \ T)
      rw [hu, hn] at h
      rw [Finset.sum_insert hi]
      linarith [ih hsub.2]
  let T := S.filter fun i => φ (S.erase i) ≤ φ S
  have ht : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∑ i ∈ T, (φ S - φ (S.erase i)) := by
      unfold T
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact mul_le_of_le_one_left (sub_nonneg.mpr h) (hb i).2
      · exact mul_nonpos_of_nonneg_of_nonpos (hb i).1 (sub_nonpos.mpr (le_of_not_ge h))
    _ ≤ φ S := (telescope T ht).trans (sub_le_self _ (hφ _))

private lemma covariance (a w : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a (fun S => countPositive w S * F S) =
      (∑ i, w i * a i) * cubeExpectation a F +
      cubeExpectation a (fun S => ∑ i ∈ S, w i * (1-a i) * (F S - F (S.erase i))) := by
  have expand (G : Finset ι → ι → ℝ) :
      cubeExpectation a (fun S => ∑ i ∈ S, G S i) =
        ∑ i, cubeExpectation a (fun S => if i ∈ S then G S i else 0) := by
    simp only [cube_eq]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Finset ι)))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [countPositive, Finset.sum_mul]
  rw [expand (fun S i => w i * F S), expand (fun S i => w i * (1-a i) * (F S - F (S.erase i))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_cube _ _ i, split_cube a F i, split_cube _ _ i, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h := (Finset.mem_filter.mp hS).2
  simp only [Finset.mem_insert_self, ↓reduceIte, if_neg h, Finset.erase_insert h]
  ring

private lemma positive_mean (a w : ι → ℝ) :
    cubeExpectation a (countPositive w) = ∑ i, w i * a i := by
  have hz : cubeExpectation a (fun _ => 0) = 0 := by simp [cubeExpectation]
  simpa [cube_one, hz] using covariance a w (fun _ => 1)

private lemma count_bound (a w : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ)
    (C : Finset ι → ℝ) (hC : ∀ S, 0 ≤ C S) (hanti : Antitone C) :
    cubeExpectation a (fun S => (1 + countPositive w S) * C S * φ S) ≤
      (cubeExpectation a (countPositive w) + 2) * cubeExpectation a (fun S => C S * φ S) := by
  let F (S : Finset ι) := C S * φ S
  let b (i : ι) := w i * (1-a i)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by
    have h := sub_nonneg.mpr (ha i).2
    exact ⟨mul_nonneg (hw i).1 h, (mul_le_of_le_one_right (hw i).1
      (sub_le_self _ (ha i).1)).trans (hw i).2⟩
  have point (S : Finset ι) : (∑ i ∈ S, b i * (F S - F (S.erase i))) ≤ F S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_drop φ hφ hs S b hb) (hC S))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (C S)]
    apply mul_le_mul_of_nonneg_left _ (hb i).1
    unfold F
    rw [mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hanti (Finset.erase_subset _ _)) (hφ _)) _
  have err : cubeExpectation a (fun S => ∑ i ∈ S, b i * (F S - F (S.erase i))) ≤
      cubeExpectation a F := by
    rw [cube_eq, cube_eq]
    exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (point S) (wt_nonneg ha S)
  have expand : cubeExpectation a (fun S => (1 + countPositive w S) * C S * φ S) =
      cubeExpectation a F + cubeExpectation a (fun S => countPositive w S * F S) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by unfold F; ring
  rw [expand, covariance, positive_mean]
  change _ ≤ _ * cubeExpectation a F
  unfold b at err
  linarith

private lemma count_one (a w : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) :
    cubeExpectation a (fun S => (1 + countPositive w S) * φ S) ≤
      (cubeExpectation a (countPositive w) + 2) * cubeExpectation a φ := by
  simpa using count_bound a w ha hw φ hφ hs (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl)

private lemma weighted_rules {Q : ℕ} (α w w' : Fin Q → ℝ)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hw' : ∀ i, w' i ∈ Set.Icc (0 : ℝ) 1)
    (φ : Finset (Fin Q) → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) :
    cubeExpectation α (fun S => (1 + countPositive w S) * φ S) ≤
      (cubeExpectation α (countPositive w) + 2) * cubeExpectation α φ ∧
    cubeExpectation α (fun S => (1 + countPositive w S) * (1 + countNegative w' S) * φ S) ≤
      (cubeExpectation α (countPositive w) + 2) * (cubeExpectation α (countNegative w') + 2) * cubeExpectation α φ := by
  refine ⟨count_one α w hα hw φ hφ hs, ?_⟩
  let C (S : Finset (Fin Q)) := 1 + countNegative w' S
  have hc (S : Finset (Fin Q)) : 0 ≤ C S :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hw' i).1)
  have hm : Antitone C := by
    intro S T h
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h) (fun i _ _ => (hw' i).1))
  refine le_trans (count_bound α w hα hw φ hφ hs C hc hm) ?_
  rw [mul_assoc]
  have hcnt : 0 ≤ cubeExpectation α (countPositive w) := by
    rw [positive_mean]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (hα i).1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← complement_cube α (fun S => C S * φ S), ← complement_cube α (countNegative w'),
    ← complement_cube α φ]
  have hsub : NonmonotoneSubmod.Shared.Submodular (fun S => φ Sᶜ) := by
    intro S T
    simpa [Finset.compl_union, Finset.compl_inter, add_comm] using hs Sᶜ Tᶜ
  have hα' (i : Fin Q) : 1 - α i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hα i).2, sub_le_self _ (hα i).1⟩
  simp only [C, countNegative, ← Finset.compl_eq_univ_sdiff, compl_compl]
  exact count_one _ w' hα' hw' (fun S => φ Sᶜ) (fun _ => hφ _) hsub


end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma branch_data (D : Measure ℝ) (hD : D = 0 ∨ (IsProbabilityMeasure D ∧ FiniteMonopolyPrice D))
    {t : ℝ} (ht : 0 < t) :
    scalarRevenue D ≠ ∞ ∧ coreMean D t ≠ ∞ ∧ tailProbability D t ≤ 1 := by
  rcases hD with rfl | ⟨hp,hf⟩
  · simp [scalarRevenue,coreMean,tailProbability]
  obtain ⟨p,_,he⟩ := hf
  refine ⟨by rw [he]; finiteness, ?_, prob_le_one⟩
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=t)) (lintegral_le_const ?_)
  exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (by split; assumption; exact ht.le)

private lemma data_scope {F : Marginals ι} (hf : BranchScope F) (i : ι) :
    (positiveBranch (F i) = 0 ∨ (IsProbabilityMeasure (positiveBranch (F i)) ∧
      FiniteMonopolyPrice (positiveBranch (F i)))) ∧
    (negativeBranch (F i) = 0 ∨ (IsProbabilityMeasure (negativeBranch (F i)) ∧
      FiniteMonopolyPrice (negativeBranch (F i)))) := by
  have := hf.1 i
  constructor
  · by_cases hi : F i (Set.Ioi 0) = 0
    · left; simp [positiveBranch,conditionalLaw,Measure.restrict_eq_zero.mpr hi]
    exact Or.inr ⟨probability_cond hi,(hf.2.2 i).1 hi⟩
  by_cases hi : F i (Set.Iio 0) = 0
  · left; simp [negativeBranch,conditionalLaw,Measure.restrict_eq_zero.mpr hi]
  have := probability_cond hi
  exact Or.inr ⟨Measure.isProbabilityMeasure_map (by fun_prop),(hf.2.2 i).2 hi⟩

private def signP (F : Marginals ι) (i : ι) := (F i).real (Set.Ioi 0)

private lemma signP_mem {F : Marginals ι} (hF : ProbabilityMarginals F) (i : ι) :
    signP F i ∈ Set.Icc (0:ℝ) 1 := by
  have := hF i
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

private lemma sign_real {F : Marginals ι} (hF : BranchScope F) (S : Finset ι) :
    signWeight F S = ENNReal.ofReal (wt (signP F) S) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  have he (i : ι) : 1 - signP F i = (F i).real (Set.Iio 0) := by
    have h := measureReal_compl (μ := F i) (measurableSet_Ioi (a := (0:ℝ)))
    rw [Set.compl_Ioi, show Set.Iic (0:ℝ) = Set.Iio 0 ∪ {0} by ext; simp [le_iff_lt_or_eq],
      measureReal_union (by simp [Set.disjoint_left]; intro a h; exact h.ne) (measurableSet_singleton _)] at h
    simpa [measureReal_def,hF.2.1 i,signP] using h.symm
  rw [← ENNReal.ofReal_toReal (show signWeight F S ≠ ∞ from by
    rw [← mass_orth F hF.1]; have : IsProbabilityMeasure (productLaw F) := by unfold productLaw; infer_instance
    exact measure_ne_top _ _)]
  congr 1
  rw [signWeight, ENNReal.toReal_prod,wt]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; exact (he i).symm

private lemma sign_lift {F : Marginals ι} (hF : BranchScope F) (z : Finset ι → ℝ≥0∞)
    (f : Finset ι → ℝ) (hn : ∀ S, 0 ≤ f S) (hz : ∀ S, z S = ENNReal.ofReal (f S)) :
    signExpectation F z = ENNReal.ofReal (cubeExpectation (signP F) f) := by
  have hp := signP_mem hF.1
  rw [signExpectation, Finset.powerset_univ,cube_eq,ENNReal.ofReal_sum_of_nonneg
    (fun S _ => mul_nonneg (wt_nonneg hp S) (hn S))]
  exact Finset.sum_congr rfl fun S _ => by
    rw [sign_real hF S,hz,ENNReal.ofReal_mul (wt_nonneg hp S)]

private lemma submod_min (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    NonmonotoneSubmod.Shared.Submodular (fun S => min (countPositive x S) (countNegative y S)) := by
  let X := countPositive x
  let Y := countNegative y
  have hm : Monotone X := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hx i)
  have hn : Antitone Y := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h) (fun i _ _ => hy i)
  intro S T
  have ha : X (S ∪ T) + X (S ∩ T) = X S + X T := Finset.sum_union_inter
  have hb : Y (S ∪ T) + Y (S ∩ T) = Y S + Y T := by
    simp only [Y,countNegative,← Finset.compl_eq_univ_sdiff,Finset.compl_union,Finset.compl_inter]
    rw [add_comm, Finset.sum_union_inter]
  change min (X (S ∪ T)) (Y (S ∪ T)) + min (X (S ∩ T)) (Y (S ∩ T)) ≤ min (X S) (Y S) + min (X T) (Y T)
  rcases le_total (X S) (Y S) with hs | hs <;> rcases le_total (X T) (Y T) with ht | ht
  · rw [min_eq_left hs,min_eq_left ht]; exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ha.le
  · rw [min_eq_left hs,min_eq_right ht,add_comm (X S)]
    exact add_le_add ((min_le_right _ _).trans (hn Finset.subset_union_right))
      ((min_le_left _ _).trans (hm Finset.inter_subset_left))
  · rw [min_eq_right hs,min_eq_left ht]
    exact add_le_add ((min_le_right _ _).trans (hn Finset.subset_union_left))
      ((min_le_left _ _).trans (hm Finset.inter_subset_right))
  · rw [min_eq_right hs,min_eq_right ht]; exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hb.le

private lemma lift_sum (x : ι → ℝ≥0∞) (hx : ∀ i, x i ≠ ∞) (S : Finset ι) :
    ∑ i ∈ S, x i = ENNReal.ofReal (∑ i ∈ S, (x i).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hx i)).symm

private lemma lift_min (x y : ι → ℝ≥0∞) (hx : ∀ i, x i ≠ ∞) (hy : ∀ i, y i ≠ ∞) (S : Finset ι) :
    min (∑ i ∈ S,x i) (∑ i ∈ Finset.univ \ S,y i) = ENNReal.ofReal
      (min (countPositive (fun i => (x i).toReal) S) (countNegative (fun i => (y i).toReal) S)) := by
  rw [lift_sum x hx, lift_sum y hy, ENNReal.ofReal_min]; rfl

private lemma weighted_sign {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F)
    (w v x y : Fin Q → ℝ≥0∞) (hw : ∀ i, w i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hx : ∀ i, x i ≠ ∞) (hy : ∀ i, y i ≠ ∞) :
    let A := fun S : Finset (Fin Q) => ∑ i ∈ S,w i
    let B := fun S : Finset (Fin Q) => ∑ i ∈ Finset.univ \ S,v i
    let P := fun S : Finset (Fin Q) => min (∑ i ∈ S,x i) (∑ i ∈ Finset.univ \ S,y i)
    signExpectation F (fun S => (1+A S)*P S) ≤ (signExpectation F A+2)*signExpectation F P ∧
    signExpectation F (fun S => (1+A S)*(1+B S)*P S) ≤
      (signExpectation F A+2)*(signExpectation F B+2)*signExpectation F P := by
  intro A B P
  let r (f : Fin Q → ℝ≥0∞) (i : Fin Q) := (f i).toReal
  let a := countPositive (r w)
  let b := countNegative (r v)
  let p := fun S => min (countPositive (r x) S) (countNegative (r y) S)
  have rn (f : Fin Q → ℝ≥0∞) (i : Fin Q) : 0 ≤ r f i := ENNReal.toReal_nonneg
  have rw1 (f : Fin Q → ℝ≥0∞) (h : ∀ i, f i ≤ 1) (i : Fin Q) : r f i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨rn f i, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h i)⟩
  have ha (S : Finset (Fin Q)) : 0 ≤ a S := Finset.sum_nonneg fun i _ => rn w i
  have hb (S : Finset (Fin Q)) : 0 ≤ b S := Finset.sum_nonneg fun i _ => rn v i
  have hp (S : Finset (Fin Q)) : 0 ≤ p S := le_min (Finset.sum_nonneg fun i _ => rn x i)
    (Finset.sum_nonneg fun i _ => rn y i)
  have ea (S : Finset (Fin Q)) : A S = ENNReal.ofReal (a S) :=
    lift_sum w (fun i => (hw i).trans_lt ENNReal.one_lt_top |>.ne) S
  have eb (S : Finset (Fin Q)) : B S = ENNReal.ofReal (b S) :=
    lift_sum v (fun i => (hv i).trans_lt ENNReal.one_lt_top |>.ne) _
  have ep (S : Finset (Fin Q)) : P S = ENNReal.ofReal (p S) := lift_min x y hx hy S
  have h₁ := sign_lift hF (fun S => (1+A S)*P S) (fun S => (1+a S)*p S)
    (fun S => mul_nonneg (add_nonneg zero_le_one (ha S)) (hp S)) (fun S => by
      rw [ea,ep,ENNReal.ofReal_mul' (hp S), ENNReal.ofReal_add zero_le_one (ha S), ENNReal.ofReal_one])
  have h₂ := sign_lift hF (fun S => (1+A S)*(1+B S)*P S) (fun S => (1+a S)*(1+b S)*p S)
    (fun S => mul_nonneg (mul_nonneg (add_nonneg zero_le_one (ha S)) (add_nonneg zero_le_one (hb S))) (hp S))
    (fun S => by rw [ea,eb,ep,ENNReal.ofReal_mul' (hp S), ENNReal.ofReal_mul (add_nonneg zero_le_one (ha S)),
      ENNReal.ofReal_add zero_le_one (ha S), ENNReal.ofReal_add zero_le_one (hb S), ENNReal.ofReal_one])
  obtain ⟨h1,h2⟩ := weighted_rules (signP F) (r w) (r v) (signP_mem hF.1) (rw1 w hw) (rw1 v hv)
    p hp (submod_min _ _ (rn x) (rn y))
  have hn (g : Finset (Fin Q) → ℝ) (hg : ∀ S, 0 ≤ g S) : 0 ≤ cubeExpectation (signP F) g := by
    rw [cube_eq]; exact Finset.sum_nonneg fun S _ => mul_nonneg (wt_nonneg (signP_mem hF.1) S) (hg S)
  rw [h₁,h₂,sign_lift hF A a ha ea,sign_lift hF B b hb eb,sign_lift hF P p hp ep]
  have hna := hn a ha
  have hnb := hn b hb
  have hnp := hn p hp
  change cubeExpectation (signP F) (fun S => (1+a S)*p S) ≤ (cubeExpectation (signP F) a+2)*cubeExpectation (signP F) p at h1
  change cubeExpectation (signP F) (fun S => (1+a S)*(1+b S)*p S) ≤
    (cubeExpectation (signP F) a+2)*(cubeExpectation (signP F) b+2)*cubeExpectation (signP F) p at h2
  constructor
  · apply le_trans (ENNReal.ofReal_le_ofReal h1)
    rw [ENNReal.ofReal_mul' hnp, ENNReal.ofReal_add hna (by norm_num)]; norm_num
  · apply le_trans (ENNReal.ofReal_le_ofReal h2)
    rw [ENNReal.ofReal_mul' hnp, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add hna (by norm_num), ENNReal.ofReal_add hnb (by norm_num)]
    norm_num

private lemma abstract_est {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F)
    (Θ t κ κB : ℝ) (hΘ : 0 < Θ) (ht : 0 < t)
    (hu : signExpectation F (uPlus F Θ) ≤ ENNReal.ofReal (κ * Θ))
    (ha : signExpectation F (tailsPlus F Θ) ≤ ENNReal.ofReal κ)
    (hφ : signExpectation F (phi F) ≤ 16 * benchmark (productLaw F))
    (hφm : signExpectation F (phiMinus F t) ≤ 35 * benchmark (productLaw F))
    (hb : signExpectation F (tailsMinus F t) ≤ ENNReal.ofReal κB)
    (hκ : 0 ≤ κ) (hκB : 0 ≤ κB) :
    optRel (productLaw F) ≤ ENNReal.ofReal (κ * Θ) +
      ENNReal.ofReal ((κ + 2) * (35 + 16 * (κB + 2))) * benchmark (productLaw F) := by
  have pos (i : Fin Q) := branch_data _ (data_scope hF i).1 hΘ
  have neg (i : Fin Q) := branch_data _ (data_scope hF i).2 ht
  let w (i : Fin Q) := tailProbability (positiveBranch (F i)) Θ
  let v (i : Fin Q) := tailProbability (negativeBranch (F i)) t
  let x (i : Fin Q) := scalarRevenue (positiveBranch (F i))
  let y (i : Fin Q) := scalarRevenue (negativeBranch (F i))
  let u (i : Fin Q) := coreMean (negativeBranch (F i)) t
  have hw (i : Fin Q) : w i ≤ 1 := (pos i).2.2
  have hv (i : Fin Q) : v i ≤ 1 := (neg i).2.2
  have hx (i : Fin Q) : x i ≠ ∞ := (pos i).1
  have hy (i : Fin Q) : y i ≠ ∞ := (neg i).1
  have hun (i : Fin Q) : u i ≠ ∞ := (neg i).2.1
  let A := tailsPlus F Θ
  let B := tailsMinus F t
  let M := phiMinus F t
  let P := phi F
  let R := benchmark (productLaw F)
  have hM : signExpectation F (fun S => (1+A S) * M S) ≤
      (signExpectation F A + 2)*signExpectation F M := (weighted_sign F hF w v x u hw hv hx hun).1
  have hP : signExpectation F (fun S => (1+A S)*(1+B S)*P S) ≤
      (signExpectation F A + 2)*(signExpectation F B + 2)*signExpectation F P :=
    (weighted_sign F hF w v x y hw hv hx hy).2
  have ha' : signExpectation F A + 2 ≤ ENNReal.ofReal (κ+2) := by
    rw [ENNReal.ofReal_add hκ (by norm_num)]; norm_num; exact ha
  have hb' : signExpectation F B + 2 ≤ ENNReal.ofReal (κB+2) := by
    rw [ENNReal.ofReal_add hκB (by norm_num)]; norm_num; exact hb
  refine le_trans (orth_relax F hF.1 hF.2.1).2.1 ?_
  calc
    _ ≤ signExpectation F (uPlus F Θ) + signExpectation F (fun S => (1+A S)*M S) +
          signExpectation F (fun S => (1+A S)*(1+B S)*P S) := by
      unfold signExpectation
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : signWeight F S = 0
      · simp [hS]
      rw [← mul_add,← mul_add]
      exact mul_le_mul_right (conditional_control F hF.1 Θ t hΘ ht S hS) _
    _ ≤ ENNReal.ofReal (κ*Θ) + ENNReal.ofReal (κ+2)*(35*R) +
          ENNReal.ofReal (κ+2)*ENNReal.ofReal (κB+2)*(16*R) :=
      add_le_add (add_le_add hu (hM.trans (mul_le_mul' ha' hφm)))
        (hP.trans (mul_le_mul' (mul_le_mul' ha' hb') hφ))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ κ+2), ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 35)
        (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]
      norm_num only [ENNReal.ofReal_ofNat]
      unfold R; ring


end

section
variable {ι : Type} [Fintype ι]

private def payoff (b : Bool) (v : Values ι) (e : Values ι × ℝ) : ℝ :=
  (if b then binaryValue v e.1 else dot v e.1) - e.2

private def prefers (b : Bool) (v : Values ι) (e d : Values ι × ℝ) : Prop :=
  payoff b v e ≤ payoff b v d ∧ (payoff b v e = payoff b v d → e.2 ≤ d.2)

private lemma prefers_trans {b : Bool} {v : Values ι} {e d w : Values ι × ℝ}
    (h : prefers b v e d) (k : prefers b v d w) : prefers b v e w := by
  refine ⟨h.1.trans k.1, fun he => ?_⟩
  exact (h.2 (by linarith [h.1, k.1])).trans (k.2 (by linarith [h.1, k.1]))

private lemma measurable_payoff (b : Bool) (f : Values ι → Values ι × ℝ) (hf : Measurable f) :
    Measurable (fun v => payoff b v (f v)) := by
  cases b <;> simp only [payoff, Bool.false_eq_true, ↓reduceIte, binaryValue, dot] <;> fun_prop

private lemma select_best (b : Bool) (M : Menu ι) (hm : M.Nonempty) :
    ∃ d : Values ι → Values ι × ℝ, Measurable d ∧
      ∀ v, d v ∈ M ∧ ∀ e ∈ M, prefers b v e (d v) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at hm
  | @insert x M hx ih =>
    by_cases hn : M.Nonempty
    · obtain ⟨d, hd, hmax⟩ := ih hn
      let c (v : Values ι) := if prefers b v (d v) x then x else d v
      have hc : Measurable c := by
        have ha := measurable_payoff b d hd
        have hb := measurable_payoff b (fun _ => x) measurable_const
        exact Measurable.ite ((measurableSet_le ha hb).inter
          ((measurableSet_eq_fun ha hb).imp (measurableSet_le hd.snd measurable_const)))
          measurable_const hd
      refine ⟨c, hc, fun v => ?_⟩
      have hxx (e : Values ι × ℝ) : prefers b v e e := ⟨le_rfl, fun _ => le_rfl⟩
      unfold c
      split_ifs with h
      · refine ⟨Finset.mem_insert_self _ _, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · exact hxx _
        exact prefers_trans ((hmax v).2 e h') h
      · refine ⟨Finset.mem_insert_of_mem (hmax v).1, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · constructor
          · exact le_of_not_gt fun hlt => h ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
          · exact fun heq => le_of_not_gt fun hlt => h ⟨heq.ge, fun _ => hlt.le⟩
        exact (hmax v).2 e h'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => x, measurable_const, fun v => ⟨Finset.mem_singleton_self _,
        fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl, fun _ => le_rfl⟩⟩⟩

private lemma best_spec {M : Menu ι} {v : Values ι} {b : Bool} {d : Values ι × ℝ}
    (hd : d ∈ M) (h : ∀ e ∈ M, prefers b v e d) :
    menuValue b M v = payoff b v d ∧ menuPayment b M v = d.2 := by
  have hv : menuValue b M v = payoff b v d := by
    refine IsGreatest.csSup_eq ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (h e he).1
  refine ⟨hv, IsGreatest.csSup_eq ⟨⟨d, hd, rfl, hv.symm⟩, ?_⟩⟩
  rintro _ ⟨e, he, rfl, heq⟩
  exact (h e he).2 (heq.trans hv)

private lemma winner (b : Bool) {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    ∃ e ∈ M, payoff b v e = menuValue b M v ∧ e.2 = menuPayment b M v ∧
      ∀ d ∈ M, prefers b v d e := by
  obtain ⟨d, _, h⟩ := select_best b M hm
  obtain ⟨he, hb⟩ := h v
  obtain ⟨hv, hp⟩ := best_spec he hb
  exact ⟨d v, he, hv.symm, hp.symm, hb⟩

private lemma valid_activation {p : Values ι} (hp : ∀ i, 0 ≤ p i) : ValidMenu (activation p) := by
  classical
  refine ⟨by simp [HasFree, activation], ?_⟩
  intro e he
  rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨T,_,rfl⟩ | rfl | rfl
  · exact ⟨Finset.sum_nonneg fun i _ => hp i, fun i => by by_cases hi : i ∈ T <;> simp [hi]⟩
  · simp
  · simp

private lemma deact_free (p : Values ι) : HasFree (deactivation p) := by
  classical
  simp [HasFree, deactivation]

private lemma rev_entry (p : Values ι) (e : Values ι × ℝ) :
    e ∈ activation p ↔ (1 - e.1, e.2) ∈ deactivation p := by
  classical
  have rev (T : Finset ι) : 1 - (fun i => if i ∈ T then (1:ℝ) else 0) =
      (fun i => if i ∈ (Finset.univ \ T) then (1:ℝ) else 0) := by
    funext i
    by_cases h : i ∈ T <;> simp [h]
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  constructor
  · intro he
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩)
      simp only [rev, ← Finset.compl_eq_univ_sdiff, compl_compl]
    · simpa using (deact_free p).2
    · simpa using (deact_free p).1
  · have back (z : Values ι × ℝ) (hz : z ∈ deactivation p) : (1-z.1,z.2) ∈ activation p := by
      rw [deactivation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨T,_,rfl⟩ | rfl | rfl
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
          (Finset.subset_univ _), ?_⟩)
        simp only [rev]
      · simpa using hf.2
      · simpa using hf.1
    intro he
    simpa using back _ he

private lemma deact_payment (p v : Values ι) :
    menuPayment false (activation p) (-v) = menuPayment false (deactivation p) v := by
  classical
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  obtain ⟨x,hx,_,px,hmax⟩ := winner false ⟨_, hf.1⟩ (-v)
  have hx' := (rev_entry p x).mp hx
  have hh (e : Values ι × ℝ) (he : e ∈ deactivation p) : prefers false v e (1-x.1,x.2) := by
    have he' : (1-e.1,e.2) ∈ activation p := (rev_entry p _).mpr (by simpa using he)
    have hy := hmax _ he'
    have h1 := dot_rev v (1-e.1)
    rw [sub_sub_cancel] at h1
    simp only [prefers, payoff, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    rw [dot_rev v x.1]
    exact ⟨by linarith [hy.1], fun eh => hy.2 (by linarith)⟩
  exact px.symm.trans (best_spec hx' hh).2.symm

variable [DecidableEq ι]

private lemma cube_mono (a b : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (F : Finset ι → ℝ) (hm : Monotone F) : cubeExpectation a F ≤ cubeExpectation b F := by
  let p (U : Finset ι) (i : ι) := if i ∈ U then b i else a i
  have h (U : Finset ι) : cubeExpectation a F ≤ cubeExpectation (p U) F := by
    induction U using Finset.induction_on with
    | empty => simp [p]
    | @insert i U hi ih =>
      refine ih.trans ?_
      rw [split_cube _ _ i, split_cube (p (insert i U)) _ i]
      refine Finset.sum_le_sum fun S _ => ?_
      have he : (∏ j ∈ Finset.univ.erase i, if j ∈ S then p (insert i U) j else 1-p (insert i U) j) =
          ∏ j ∈ Finset.univ.erase i, if j ∈ S then p U j else 1-p U j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [p, (Finset.mem_erase.mp hj).1]
      rw [he]
      apply mul_le_mul_of_nonneg_left
      · simp only [p, Finset.mem_insert_self, ↓reduceIte, if_neg hi]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hab i))
          (sub_nonneg.mpr (hm (Finset.subset_insert i S)))]
      · refine Finset.prod_nonneg fun j _ => ?_
        have hp : p U j ∈ Set.Icc (0 : ℝ) 1 := by unfold p; split; exact hb j; exact ha j
        split
        · exact hp.1
        · exact sub_nonneg.mpr hp.2
  simpa [p] using h Finset.univ

private lemma fair_shield (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, 1 / 2 ≤ a i) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    1 / 2 ≤ cubeExpectation a (fun S => if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0) := by
  let b (_ : ι) : ℝ := 1 / 2
  let F (S : Finset ι) : ℝ := if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0
  have hm : Monotone F := by
    intro S T hst
    unfold F
    have hsum : (∑ i ∈ S, r i) ≤ ∑ i ∈ T, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => hr i
    split_ifs with h h' <;> norm_num
    exact h' (h.trans hsum)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by norm_num [b]
  refine le_trans ?_ (cube_mono b a hb ha hf F hm)
  have hc : cubeExpectation b (fun S => F Sᶜ) = cubeExpectation b F := by
    simpa only [b, show (1:ℝ)-1/2 = 1/2 by norm_num] using complement_cube b F
  have hpair (S : Finset ι) : 1 ≤ F S + F Sᶜ := by
    have h : (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i ∨ (∑ i, r i) / 2 ≤ ∑ i ∈ Sᶜ, r i := by
      rcases le_total (∑ i ∈ S, r i) (∑ i ∈ Sᶜ, r i) with h | h
      · right
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add h le_rfl)
      · left
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add le_rfl h)
    unfold F
    rcases h with h | h <;> rw [if_pos h] <;> split <;> norm_num
  have hp : cubeExpectation b (fun _ => 1) ≤ cubeExpectation b F + cubeExpectation b (fun S => F Sᶜ) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpair S) (wt_nonneg hb S)
  rw [hc, cube_one] at hp
  linarith

private def earned (S : Finset ι) (r : ι → ℝ) (U : Finset ι) : ℝ :=
  (∑ i ∈ U, if i ∈ S then r i / 2 else 0) *
    (if (∑ i, if i ∈ S then 0 else r i) / 2 ≤ ∑ i ∈ U, if i ∈ S then 0 else r i then 1 else 0)

private lemma half_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ x/2 := by linarith

private lemma earned_nonneg (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (U : Finset ι) :
    0 ≤ earned S r U := by
  apply mul_nonneg (Finset.sum_nonneg fun i _ => by split; exact half_nonneg (hr _); exact le_rfl)
  split <;> norm_num

private lemma earned_mean (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (a : ι → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hf : ∀ i, 1/2 ≤ a i) :
    (∑ i ∈ S, r i) ≤ 8 * cubeExpectation a (earned S r) := by
  let b (i : ι) := if i ∈ S then 0 else r i
  let w (i : ι) := if i ∈ S then r i / 2 else 0
  let G (U : Finset ι) : ℝ := if (∑ i, b i) / 2 ≤ ∑ i ∈ U, b i then 1 else 0
  have hb (i : ι) : 0 ≤ b i := by unfold b; split; exact le_rfl; exact hr i
  have heg : 1/2 ≤ cubeExpectation a G := fair_shield a ha hf b hb
  have err (U : Finset ι) : (∑ i ∈ U, w i * (1 - a i) * (G U - G (U.erase i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases h : i ∈ S
    · have he : ∑ j ∈ U.erase i, b j = ∑ j ∈ U, b j := by
        simpa [show b i = 0 by simp [b,h]] using Finset.sum_erase_add U b hi
      simp [G, he]
    · simp [w,h]
  have hw : (∑ i ∈ S, r i) / 4 ≤ ∑ i, w i * a i := by
    have h1 : (∑ i ∈ S, r i) / 4 = ∑ i, w i * (1/2) := by
      rw [← Finset.sum_mul, show (∑ i, w i) = (∑ i ∈ S, r i) / 2 by
        simp [w, Finset.sum_ite_mem, Finset.sum_div]]
      ring
    rw [h1]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i)
      (by unfold w; split; exact half_nonneg (hr _); exact le_rfl)
  have eq : cubeExpectation a (earned S r) = (∑ i, w i * a i) * cubeExpectation a G := by
    change cubeExpectation a (fun U => countPositive w U * G U) = _
    rw [covariance]
    simp only [err]
    simp [cubeExpectation]
  have hn : 0 ≤ ∑ i ∈ S, r i := Finset.sum_nonneg fun i _ => hr i
  rw [eq]
  linarith [mul_le_mul hw heg (by norm_num) (by linarith)]

private lemma sum_off (S : Finset ι) (r : ι → ℝ) :
    (∑ i, if i ∈ S then 0 else r i) = ∑ i ∈ Finset.univ \ S, r i := by
  have h : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [← h, Finset.sum_filter]; simp

private lemma collect_payment (S U : Finset ι) (r p v : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i) (hpS : ∀ i ∈ S, p i = r i / 2)
    (hs : (∑ i ∈ S, r i) ≤ ∑ i ∈ Finset.univ \ S, r i)
    (hv : ∀ i ∉ S, v i ≤ 0)
    (hu : ∀ i ∈ U, if i ∈ S then r i ≤ v i else r i ≤ -v i) :
    earned S r U ≤ menuPayment false (activation p) v := by
  classical
  obtain ⟨e,he,ue,pe,be⟩ := winner false ⟨_, (valid_activation hp).1.1⟩ v
  have hn := (valid_activation hp).2 _ he |>.1
  unfold earned
  split_ifs with hw
  case neg => rw [mul_zero, ← pe]; exact hn
  rw [mul_one]
  let T := Finset.univ.filter fun i => p i ≤ v i
  let a : Values ι := fun i => if i ∈ T then 1 else 0
  let q := ∑ i ∈ T, p i
  have hentry : (a,q) ∈ activation p := Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨T, Finset.mem_powerset.mpr (Finset.subset_univ _), by
      apply Prod.ext
      · funext i; by_cases hi : i ∈ T <;> simp [a,hi]
      · rfl⟩)
  have util (R : Finset ι) : payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) =
      ∑ i, if i ∈ R then v i - p i else 0 := by
    simp [payoff, dot, mul_ite, Finset.sum_ite_mem, Finset.sum_sub_distrib]
  have ha : payoff false v (a,q) = ∑ i, max (v i-p i) 0 := by
    rw [show payoff false v (a,q) = _ from util T]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i ≤ v i
    · simp [T,h,max_eq_left (sub_nonneg.mpr h)]
    · simp [T,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have h0 : 0 ≤ payoff false v (a,q) := by
    rw [ha]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h1 : (∑ i, v i) ≤ payoff false v (a,q) := by
    rw [ha]
    have hsum : (∑ i, v i) ≤ (∑ i, max (v i-p i) 0) +
        (∑ i ∈ S, r i) / 2 - (∑ i ∈ U, if i ∈ S then 0 else r i) := by
      rw [Finset.sum_div, ← show (∑ i, if i ∈ S then r i/2 else 0) = ∑ i ∈ S, r i/2 by
        rw [Finset.sum_ite_mem, Finset.univ_inter],
        ← show (∑ i, if i ∈ U then (if i ∈ S then 0 else r i) else 0) =
          ∑ i ∈ U, if i ∈ S then 0 else r i by rw [Finset.sum_ite_mem, Finset.univ_inter],
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [if_pos hi, ite_self, sub_zero]
        linarith [le_max_left (v i - p i) (0:ℝ), hpS i hi]
      by_cases hj : i ∈ U
      · have h := hu i hj
        rw [if_neg hi] at h
        rw [if_neg hi, if_pos hj, if_neg hi]
        linarith [le_max_right (v i - p i) (0:ℝ)]
      rw [if_neg hi, if_neg hj]
      linarith [hv i hi, le_max_right (v i - p i) (0:ℝ)]
    rw [sum_off] at hw
    linarith
  have hbest : payoff false v e ≤ payoff false v (a,q) := by
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨R,_,rfl⟩ | rfl | rfl
    · rw [ha]
      convert (show payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) ≤
          ∑ i, max (v i-p i) 0 from ?_) using 1
      · congr 2; funext i; by_cases hi : i ∈ R <;> simp [hi]
      rw [util R]
      exact Finset.sum_le_sum fun i _ => by split; exact le_max_left _ _; exact le_max_right _ _
    · simpa [payoff,dot] using h0
    · simpa [payoff,dot] using h1
  rw [← pe]
  refine le_trans ?_ ((be _ hentry).2 (le_antisymm (be _ hentry).1 hbest))
  change _ ≤ ∑ i ∈ T, p i
  rw [Finset.sum_ite_mem]
  have hsub : U ∩ S ⊆ T := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
    have h := hu i h1
    rw [if_pos h2] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hpS i h2, hr i]⟩
  exact le_trans (Finset.sum_le_sum (fun i hi => (hpS i (Finset.mem_inter.mp hi).2).ge))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hp i)

private lemma rectangle_bound (F : Marginals ι) (hF : ProbabilityMarginals F)
    (L H : ι → Set ℝ) (hL : ∀ i, MeasurableSet (L i)) (hH : ∀ i, MeasurableSet (H i))
    (hpos : ∀ i, F i (L i) ≠ 0)
    (hh : ∀ i, 1 / 2 ≤ (F i).real (L i ∩ H i) / (F i).real (L i))
    (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (G : Values ι → ℝ≥0∞)
    (hG : ∀ (v : Values ι) (U : Finset ι), (∀ i, v i ∈ L i) → (∀ i ∈ U, v i ∈ H i) →
      ENNReal.ofReal (earned S r U) ≤ G v) :
    (∏ i, F i (L i)) * ENNReal.ofReal (∑ i ∈ S, r i) ≤ 8 * ∫⁻ v in Set.univ.pi L, G v ∂Measure.pi F := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let a (i : ι) := (F i).real (L i ∩ H i) / (F i).real (L i)
  have hl (i : ι) : 0 < (F i).real (L i) := ENNReal.toReal_pos (hpos i) (measure_ne_top _ _)
  have ha (i : ι) : a i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_trans (by norm_num) (hh i), (div_le_one (hl i)).mpr (measureReal_mono Set.inter_subset_left)⟩
  let C (U : Finset ι) (i : ι) := if i ∈ U then L i ∩ H i else L i \ H i
  let B (U : Finset ι) := Set.univ.pi (C U)
  have hm (U : Finset ι) : MeasurableSet (B U) := by
    refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
    unfold C; split; exact (hL i).inter (hH i); exact (hL i).diff (hH i)
  have hb {U : Finset ι} {v : Values ι} (h : v ∈ B U) (i : ι) :
      v i ∈ L i ∧ (i ∈ U ↔ v i ∈ H i) := by
    have hv := h i (Set.mem_univ i)
    by_cases hi : i ∈ U <;> simp [C,hi] at hv ⊢ <;> exact hv
  have hd : (↑(Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint B := by
    intro U _ V _ hne
    exact Set.disjoint_left.mpr fun v hu hv => hne (Finset.ext fun i =>
      (hb hu i).2.trans (hb hv i).2.symm)
  have hsub : (⋃ U ∈ (Finset.univ : Finset (Finset ι)), B U) ⊆ Set.univ.pi L := by
    intro v hv i _
    obtain ⟨U,_,h⟩ := Set.mem_iUnion₂.mp hv
    exact (hb h i).1
  have hprob (U : Finset ι) : Measure.pi F (B U) = (∏ i, F i (L i)) * ENNReal.ofReal (wt a U) := by
    have he : (Measure.pi F).real (B U) = (∏ i, (F i).real (L i)) * wt a U := by
      unfold B
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, wt, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hposi := hl i
      by_cases h : i ∈ U
      · simp only [C,if_pos h, ← measureReal_def, a]
        field_simp
      · simp only [C,if_neg h, ← measureReal_def,a,mul_sub,mul_one]
        have eq : (F i).real (L i) * ((F i).real (L i ∩ H i) / (F i).real (L i)) =
            (F i).real (L i ∩ H i) := by field_simp
        rw [eq]
        linarith [measureReal_inter_add_diff (μ := F i) (s := L i) (hH i)]
    have hp : (∏ i, (F i).real (L i)) = (∏ i, F i (L i)).toReal :=
      (ENNReal.toReal_prod _ _).symm
    rw [hp] at he
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi F) (B U)), ← measureReal_def, he,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by rw [← Measure.pi_pi]; exact measure_ne_top _ _)]
  have he := earned_mean S r hr a ha hh
  let A := ∏ i, F i (L i)
  calc
    _ ≤ A * ENNReal.ofReal (8 * cubeExpectation a (earned S r)) := by
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _
    _ = 8 * ∑ U, ENNReal.ofReal (earned S r U) * Measure.pi F (B U) := by
      rw [cube_eq, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
        ENNReal.ofReal_sum_of_nonneg (fun U _ => mul_nonneg (wt_nonneg ha U) (earned_nonneg S r hr U))]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [hprob, ENNReal.ofReal_mul (wt_nonneg ha U)]
      unfold A
      ac_rfl
    _ ≤ 8 * ∫⁻ v in ⋃ U ∈ (Finset.univ : Finset (Finset ι)), B U, G v ∂Measure.pi F := by
      rw [lintegral_biUnion_finset hd (fun U _ => hm U) G]
      apply mul_le_mul_right
      refine Finset.sum_le_sum fun U _ => ?_
      rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hm U)] with v hv
      exact hG v U (fun i => (hb hv i).1) fun i hi => (hb hv i).2.mp hi
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hsub) _

private lemma tail_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L H : Set ℝ}
    (hl : D L ≠ 0) (hh : MeasurableSet H)
    (h : (1/2 : ℝ≥0∞) ≤ conditionalLaw D L H) : 1/2 ≤ D.real (L ∩ H) / D.real L := by
  rw [conditionalLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hh, Set.inter_comm] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hl) (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div] at ht
  norm_num at ht
  rw [measureReal_def, measureReal_def]
  simpa [div_eq_mul_inv, mul_comm] using ht

private lemma branch_finite {D : Measure ℝ} [IsProbabilityMeasure D] (h : FiniteMonopolyPrice D) :
    scalarRevenue D ≠ ∞ := by
  obtain ⟨p,_,he⟩ := h
  rw [he]; finiteness

private def posPrice (F : Marginals ι) (i : ι) := (branchRevenue (F i) true).toReal / 2
private def negPrice (F : Marginals ι) (i : ι) := (branchRevenue (F i) false).toReal / 2
private def earnPos (F : Marginals ι) (v : Values ι) :=
  ENNReal.ofReal (menuPayment false (activation (posPrice F)) v)
private def earnNeg (F : Marginals ι) (v : Values ι) :=
  ENNReal.ofReal (menuPayment false (deactivation (negPrice F)) v)

private lemma side_pay (F : Marginals ι) (hf : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0)
    (hp : ∀ i ∈ S, FiniteMonopolyPrice (positiveBranch (F i)) ∧ HalfTail (positiveBranch (F i)))
    (hn : ∀ i ∉ S, FiniteMonopolyPrice (negativeBranch (F i)) ∧ HalfTail (negativeBranch (F i))) :
    signWeight F S * phi F S ≤ 8 * ∫⁻ v in Set.univ.pi (sideSet S), earnPos F v ∂Measure.pi F ∨
    signWeight F S * phi F S ≤ 8 * ∫⁻ v in Set.univ.pi (sideSet S), earnNeg F v ∂Measure.pi F := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  have hL (i : ι) : F i (sideSet S i) ≠ 0 := by
    rw [sign_eq] at hs
    exact Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)
  let R (i : ι) := if i ∈ S then branchRevenue (F i) true else branchRevenue (F i) false
  let r (i : ι) := (R i).toReal
  have hr (i : ι) : 0 ≤ r i := ENNReal.toReal_nonneg
  let mag (i : ι) (x : ℝ) := if i ∈ S then x else -x
  let H (i : ι) := {x | R i ≤ ENNReal.ofReal (mag i x)}
  have hm (i : ι) : MeasurableSet (H i) := by
    have hmag : Measurable (mag i) := by unfold mag; split_ifs <;> fun_prop
    exact measurableSet_le measurable_const hmag.ennreal_ofReal
  have ht (i : ι) : R i ≠ ∞ ∧ 1 / 2 ≤ (F i).real (sideSet S i ∩ H i) / (F i).real (sideSet S i) := by
    constructor
    · by_cases hi : i ∈ S
      · have : IsProbabilityMeasure (positiveBranch (F i)) := probability_cond
          (by simpa [sideSet,hi] using hL i)
        simpa [R,hi,branchRevenue] using branch_finite (hp i hi).1
      · have : IsProbabilityMeasure (conditionalLaw (F i) (Set.Iio 0)) := probability_cond
          (by simpa [sideSet,hi] using hL i)
        have : IsProbabilityMeasure (negativeBranch (F i)) := Measure.isProbabilityMeasure_map (by fun_prop)
        simpa [R,hi,branchRevenue] using branch_finite (hn i hi).1
    · apply tail_cond (hL i) (hm i)
      by_cases hi : i ∈ S
      · simpa [sideSet, H, R, mag, hi, branchRevenue, HalfTail, positiveBranch] using (hp i hi).2
      · have hb := (hn i hi).2
        unfold HalfTail at hb
        have hmeas : MeasurableSet {x | scalarRevenue (negativeBranch (F i)) ≤ ENNReal.ofReal x} :=
          measurableSet_le measurable_const measurable_id.ennreal_ofReal
        rw [show negativeBranch (F i) = Measure.map (fun x : ℝ => -x) (conditionalLaw (F i) (Set.Iio 0)) from rfl,
          Measure.map_apply (f := fun x : ℝ => -x) (by fun_prop)
            (show MeasurableSet {x | scalarRevenue (Measure.map (fun y : ℝ => -y) (conditionalLaw (F i) (Set.Iio 0))) ≤ ENNReal.ofReal x} from hmeas)] at hb
        simpa [sideSet,H,R,mag,hi,branchRevenue,negativeBranch,Set.preimage] using hb
  have hu (v : Values ι) (U : Finset ι) (hv : ∀ i, v i ∈ sideSet S i) (hu : ∀ i ∈ U, v i ∈ H i)
      (i : ι) (hi : i ∈ U) : r i ≤ mag i (v i) := by
    have hnn : 0 ≤ mag i (v i) := by
      unfold mag; split_ifs with h
      · exact ((sign_mem hv i).1 h).le
      · exact neg_nonneg.mpr ((sign_mem hv i).2 h).le
    exact ENNReal.toReal_le_of_le_ofReal hnn (hu i hi)
  have ha : aBar F S = ENNReal.ofReal (∑ i ∈ S, r i) := by
    rw [aBar, ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i)]
    exact Finset.sum_congr rfl fun i hi => by unfold r; rw [ENNReal.ofReal_toReal (ht i).1]; simp [R,hi]
  have hb : bBar F S = ENNReal.ofReal (∑ i ∈ Sᶜ, r i) := by
    rw [bBar, Finset.compl_eq_univ_sdiff, ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i)]
    exact Finset.sum_congr rfl fun i hi => by unfold r; rw [ENNReal.ofReal_toReal (ht i).1]; simp [R,(Finset.mem_sdiff.mp hi).2]
  rcases le_total (∑ i ∈ S,r i) (∑ i ∈ Sᶜ,r i) with h | h
  · left
    rw [phi, ha, hb, min_eq_left (ENNReal.ofReal_le_ofReal h), sign_eq]
    refine rectangle_bound F hf _ H (sideMeas _) hm hL (fun i => (ht i).2) _ r hr _ ?_
    intro v U hv hU
    refine ENNReal.ofReal_le_ofReal (collect_payment S U r (posPrice F) v hr
      (fun _ => half_nonneg ENNReal.toReal_nonneg) (fun i hi => by simp [posPrice,r,R,hi])
      (by simpa [Finset.compl_eq_univ_sdiff] using h) (fun i hi => ((sign_mem hv i).2 hi).le) ?_)
    intro i hi
    by_cases he : i ∈ S <;> simpa [he,mag] using hu v U hv hU i hi
  · right
    rw [phi, ha, hb, min_eq_right (ENNReal.ofReal_le_ofReal h), sign_eq]
    refine rectangle_bound F hf _ H (sideMeas _) hm hL (fun i => (ht i).2) _ r hr _ ?_
    intro v U hv hU
    rw [earnNeg, ← deact_payment]
    refine ENNReal.ofReal_le_ofReal (collect_payment Sᶜ U r (negPrice F) (-v) hr
      (fun _ => half_nonneg ENNReal.toReal_nonneg)
      (fun i hi => by simp [negPrice,r,R,Finset.mem_compl.mp hi])
      (by rw [← Finset.compl_eq_univ_sdiff, compl_compl]; exact h) ?_ ?_)
    · intro i hi
      exact neg_nonpos.mpr ((sign_mem hv i).1 (by simpa using hi)).le
    · intro i hi
      by_cases he : i ∈ S <;> simpa [he,mag] using hu v U hv hU i hi

private lemma earnPos_le (F : Marginals ι) :
    (∫⁻ v, earnPos F v ∂Measure.pi F) ≤ sRevBoth (productLaw F) :=
  le_max_of_le_left (le_iSup_of_le (posPrice F)
    (le_iSup_of_le (fun _ => half_nonneg ENNReal.toReal_nonneg) le_rfl))

private lemma earnNeg_le (F : Marginals ι) :
    (∫⁻ v, earnNeg F v ∂Measure.pi F) ≤ sRevBoth (productLaw F) :=
  le_max_of_le_right (le_iSup_of_le (negPrice F)
    (le_iSup_of_le (fun _ => half_nonneg ENNReal.toReal_nonneg) le_rfl))

private lemma sign_sum_le (F : Marginals ι) (G : Values ι → ℝ≥0∞) :
    (∑ S : Finset ι, ∫⁻ v in Set.univ.pi (sideSet S), G v ∂Measure.pi F) ≤ ∫⁻ v, G v ∂Measure.pi F := by
  have hd : (↑(Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint
      (fun S => Set.univ.pi (sideSet S)) := by
    intro S _ T _ hne
    apply Set.disjoint_left.mpr
    intro v hs ht
    apply hne
    ext i
    have hx := sign_mem (v:=v) (S:=S) (fun i => hs i (Set.mem_univ _)) i
    have hy := sign_mem (v:=v) (S:=T) (fun i => ht i (Set.mem_univ _)) i
    exact ⟨fun hi => Classical.byContradiction fun he => (hx.1 hi).not_ge (hy.2 he).le,
      fun hi => Classical.byContradiction fun he => (hy.1 hi).not_ge (hx.2 he).le⟩
  rw [← lintegral_biUnion_finset hd (fun S _ => MeasurableSet.pi (Set.to_countable _)
    (fun i _ => sideMeas S i)) G]
  exact (lintegral_mono_set (Set.subset_univ _)).trans (by rw [Measure.restrict_univ])

private lemma cond_small {Q : ℕ} (F : Marginals (Fin Q))
    (hF : BranchScope F) (hhalf : BranchHalfTail F) :
    signExpectation F (phi F) ≤ 16 * benchmark (productLaw F) := by
  rw [signExpectation, Finset.powerset_univ]
  calc
    _ ≤ ∑ S : Finset (Fin Q),
        ((8 * ∫⁻ v in Set.univ.pi (sideSet S), earnPos F v ∂Measure.pi F) +
        (8 * ∫⁻ v in Set.univ.pi (sideSet S), earnNeg F v ∂Measure.pi F)) := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hs : signWeight F S = 0
      · rw [hs, zero_mul]; exact bot_le
      have hl (i : Fin Q) : F i (sideSet S i) ≠ 0 := by
        rw [sign_eq] at hs
        exact Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)
      have hp (i : Fin Q) (hi : i ∈ S) := (show F i (Set.Ioi 0) ≠ 0 by simpa [sideSet,hi] using hl i)
      have hn (i : Fin Q) (hi : i ∉ S) := (show F i (Set.Iio 0) ≠ 0 by simpa [sideSet,hi] using hl i)
      rcases side_pay F hF.1 S hs
        (fun i hi => ⟨(hF.2.2 i).1 (hp i hi), (hhalf i).1 (hp i hi)⟩)
        (fun i hi => ⟨(hF.2.2 i).2 (hn i hi), (hhalf i).2 (hn i hi)⟩) with h | h
      · exact le_add_right h
      · exact le_add_left h
    _ ≤ 8 * benchmark (productLaw F) + 8 * benchmark (productLaw F) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_right ((sign_sum_le F _).trans
        ((earnPos_le F).trans (le_max_left _ _))) _) (mul_le_mul_right ((sign_sum_le F _).trans
        ((earnNeg_le F).trans (le_max_left _ _))) _)
    _ = _ := by rw [← add_mul]; norm_num


end

section
variable {ι : Type} [Fintype ι]

private lemma menu_meas (b : Bool) {M : Menu ι} (hm : M.Nonempty) : Measurable (menuPayment b M) := by
  obtain ⟨d, hd, h⟩ := select_best b M hm
  have he : menuPayment b M = fun v => (d v).2 := funext fun v => (best_spec (h v).1 (h v).2).2
  rw [he]; exact hd.snd

private def post (p : ℝ) (x : ℝ) := (Set.Ici p).indicator (fun _ => ENNReal.ofReal p) x

private lemma post_meas (p : ℝ) : Measurable (post p) := measurable_const.indicator measurableSet_Ici

private lemma single_finite (D : Measure ℝ) [IsProbabilityMeasure D]
    (h : D (Set.Ioi 0) ≠ 0 → FiniteMonopolyPrice (positiveBranch D)) : scalarRevenue D ≠ ∞ := by
  have hpos : scalarRevenue (positiveBranch D) ≠ ∞ := by
    by_cases h' : D (Set.Ioi 0) = 0
    · simp [positiveBranch,conditionalLaw,Measure.restrict_eq_zero.mpr h',scalarRevenue]
    have : IsProbabilityMeasure (positiveBranch D) := probability_cond h'
    exact branch_finite (h h')
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top D (Set.Ioi 0)) hpos) ?_
  refine iSup_le fun p => iSup_le fun hp => ?_
  rcases hp.eq_or_lt with he | hlt
  · subst p; simp
  have he : D (Set.Ici p) = D (Set.Ioi 0) * positiveBranch D (Set.Ici p) := by
    change _ = (D (Set.Ioi 0) • conditionalLaw D (Set.Ioi 0)) (Set.Ici p)
    rw [cond_scale, Measure.restrict_apply measurableSet_Ici, Set.inter_eq_self_of_subset_left
      (Set.Ici_subset_Ioi.mpr hlt)]
  rw [he, mul_left_comm]
  apply mul_le_mul_right
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

private lemma neg_pos_branch (D : Measure ℝ) :
    positiveBranch (Measure.map (fun x : ℝ => -x) D) = negativeBranch D := by
  have he : (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext; simp
  unfold positiveBranch negativeBranch conditionalLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, he, Measure.map_smul]
  congr 1
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi),
    Set.preimage_inter,he,Measure.map_apply (by fun_prop) hA, Measure.restrict_apply ((show Measurable (fun x : ℝ => -x) by fun_prop) hA)]

private lemma act_post (p : Values ι) (hp : ∀ i, 0 ≤ p i) (v : Values ι) :
    ENNReal.ofReal (menuPayment false (activation p) v) ≤ ∑ i, post (p i) (v i) := by
  classical
  obtain ⟨e, he, _, heq, hmax⟩ := winner false ⟨_,(valid_activation hp).1.1⟩ v
  rw [← heq]
  rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨T,_,rfl⟩ | rfl | rfl
  · let item (U : Finset ι) : Values ι × ℝ := ((fun i => if i ∈ U then 1 else 0),∑ i ∈ U,p i)
    have hu (U : Finset ι) : payoff false v (item U) = ∑ i ∈ U, (v i-p i) := by
      simp [item,payoff,dot,mul_ite,Finset.sum_ite_mem,Finset.sum_sub_distrib]
    change ENNReal.ofReal (∑ i ∈ T,p i) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
    refine Finset.sum_le_sum fun i hi => ?_
    have hm : item (T.erase i) ∈ activation p := Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_powerset.mpr (Finset.subset_univ (T.erase i)), rfl⟩)
    have he := (hmax _ hm).1
    change payoff false v (item (T.erase i)) ≤ payoff false v (item T) at he
    rw [hu,hu] at he
    have hx : p i ≤ v i := by linarith [Finset.sum_erase_add T (fun j => v j-p j) hi]
    rw [post,Set.indicator_of_mem (show v i ∈ Set.Ici (p i) from hx)]
  · simp
  · simp

private lemma plus_le (F : Marginals ι) (hf : ProbabilityMarginals F) :
    sRevPlus (productLaw F) ≤ ∑ i, scalarRevenue (F i) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  refine iSup_le fun p => iSup_le fun hp => ?_
  refine le_trans (lintegral_mono (μ := Measure.pi F) (act_post p hp)) ?_
  rw [lintegral_finsetSum _ (f := fun i (v : Values ι) => post (p i) (v i)) (fun i _ => (post_meas (p i)).comp (measurable_pi_apply i))]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (le_iSup_of_le (p i) (le_iSup_of_le (hp i) le_rfl) :
    ENNReal.ofReal (p i) * F i (Set.Ici (p i)) ≤ scalarRevenue (F i))
  exact le_of_eq (((measurePreserving_eval F i).lintegral_comp (post_meas (p i))).trans
    (lintegral_indicator_const measurableSet_Ici _))

private lemma full_le (F : Marginals ι) (hf : ProbabilityMarginals F) :
    fullRev (productLaw F) ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, scalarRevenue (F i) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  refine iSup_le fun p => iSup_le fun hp => ?_
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  by_cases h : Nonempty ι
  case neg =>
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp [positiveTotal, hp'.not_ge]
  let q := p / (Fintype.card ι : ℝ)
  have hcard : 0 < (Fintype.card ι : ℝ) := by positivity
  have hq : 0 < q := div_pos hp' hcard
  have hmul : q * (Fintype.card ι : ℝ) = p := div_mul_cancel₀ p hcard.ne'
  have hsub : {v : Values ι | p ≤ positiveTotal v ∧ p ≤ negativeTotal v} ⊆
      ⋃ i, Function.eval i ⁻¹' Set.Ici q := by
    intro v hv
    have hsum : (∑ _ : ι, q) ≤ ∑ i, max (v i) 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, hmul]
      exact hv.1
    obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    exact Set.mem_iUnion.mpr ⟨i, (le_max_iff.mp hi).resolve_right hq.not_ge⟩
  have hm : productLaw F {v | p ≤ positiveTotal v ∧ p ≤ negativeTotal v} ≤ ∑ i, F i (Set.Ici q) := by
    apply le_trans (measure_mono hsub)
    apply le_trans (measure_iUnion_le _)
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun i _ => ((measurePreserving_eval F i).measure_preimage
      measurableSet_Ici.nullMeasurableSet).le
  refine le_trans (mul_le_mul_right hm (ENNReal.ofReal p)) ?_
  rw [← hmul, ENNReal.ofReal_mul hq.le, ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal q), mul_assoc]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_iSup_of_le q (le_iSup_of_le hq.le le_rfl)

private lemma finite_bench (F : Marginals ι) (hF : BranchScope F) : benchmark (productLaw F) ≠ ∞ := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  have hf : ∀ i, IsProbabilityMeasure (reflectedMarginals F i) := reflect_prob F hF.1
  have hneg : sRevMinus (productLaw F) = sRevPlus (productLaw (reflectedMarginals F)) := by
    rw [reflect_law F hF.1, sRevMinus, sRevPlus]
    refine iSup_congr fun p => iSup_congr fun hp => ?_
    rw [menuRevenue, menuRevenue, lintegral_map (menu_meas false ⟨_, (valid_activation hp).1.1⟩).ennreal_ofReal (by fun_prop)]
    simp_rw [deact_payment]
  have hp : ∑ i, scalarRevenue (F i) ≠ ∞ := ENNReal.sum_ne_top.mpr
    fun i _ => single_finite _ (hF.2.2 i).1
  have hn : ∑ i, scalarRevenue (reflectedMarginals F i) ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr fun i _ => single_finite _ ?_
    rw [reflectedMarginals, neg_pos_branch, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      show (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 by ext; simp]
    exact (hF.2.2 i).2
  rw [benchmark,sRevBoth,hneg]
  exact (max_lt (max_lt ((plus_le F hF.1).trans_lt (lt_top_iff_ne_top.mpr hp))
    ((plus_le _ hf).trans_lt (lt_top_iff_ne_top.mpr hn))) ((full_le F hF.1).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by finiteness) hp)))).ne

private def unitCost (b : Bool) (t : ℝ) (x : ℝ) : ℝ := min (max (if b then x else -x) 0) t / t

private lemma unit_mem (b : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    unitCost b t x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (le_min (le_max_right _ _) ht.le) ht.le, (div_le_one ht).mpr (min_le_right _ _)⟩

private lemma unit_int (D : Measure ℝ) [IsProbabilityMeasure D] (b : Bool) {t : ℝ} (ht : 0 < t) :
    Integrable (unitCost b t) D := by
  have hm : Measurable (unitCost b t) := by unfold unitCost; cases b <;> simp <;> fun_prop
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall
    fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (unit_mem b ht x).1]; exact (unit_mem b ht x).2)

private lemma censor_eq (F : Marginals ι) (hF : ProbabilityMarginals F) (b : Bool) {t : ℝ} (ht : 0 < t) :
    censoredExpectation F b t = ENNReal.ofReal (t * ∑ i, ∫ x, unitCost b t x ∂F i) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have hcost (v : Values ι) : censoredTotal b t v = ∑ i, t * unitCost b t (v i) := by
    exact Finset.sum_congr rfl fun i _ => by unfold unitCost; field_simp
  have hm : Measurable (unitCost b t) := by unfold unitCost; cases b <;> simp <;> fun_prop
  unfold censoredExpectation productLaw
  simp_rw [hcost]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le
      (integral_nonneg (fun x => (unit_mem b ht x).1)))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le (unit_mem b ht _).1)]
  rw [lintegral_finsetSum _ (f := fun i (v : Values ι) => ENNReal.ofReal (t * unitCost b t (v i)))
    (fun i _ => (measurable_const.mul
    (hm.comp (measurable_pi_apply i))).ennreal_ofReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((unit_int (F i) b ht).const_mul t)
    (Filter.Eventually.of_forall fun x => mul_nonneg ht.le (unit_mem b ht x).1)]
  exact (measurePreserving_eval F i).lintegral_comp (measurable_const.mul hm).ennreal_ofReal

private lemma prod_gap (f : ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (U : Finset ι) :
    1 - (∑ i ∈ U, f i) ≤ ∏ i ∈ U, (1-f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ i ∈ U, f i := Finset.sum_nonneg fun j _ => (hf j).1
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hf i).2), mul_nonneg hs (hf i).1]

private lemma censor_tail (F : Marginals ι) (hF : ProbabilityMarginals F) (b : Bool)
    {t : ℝ} (ht : 0 < t) (he : ENNReal.ofReal (5*t/3) ≤ censoredExpectation F b t) :
    (productLaw F).real {v | (if b then positiveTotal v else negativeTotal v) < t/10} ≤ 1/3 := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let g := unitCost b t
  let A := {v : Values ι | (if b then positiveTotal v else negativeTotal v) < t/10}
  have hA : MeasurableSet A := by
    unfold A positiveTotal negativeTotal
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact measurableSet_lt (by fun_prop) measurable_const
  have hg : Measurable g := by unfold g unitCost; cases b <;> simp <;> fun_prop
  have hu (x : ℝ) : 1-g x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (unit_mem b ht x).2, sub_le_self _ (unit_mem b ht x).1⟩
  have hi : Integrable (fun v : Values ι => ∏ i, (1-g (v i))) (Measure.pi F) := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hu _).1)]
      exact Finset.prod_le_one (fun i _ => (hu _).1) (fun i _ => (hu _).2)
  have bound : (Measure.pi F).real A * (9/10) ≤ ∫ v, ∏ i, (1-g (v i)) ∂Measure.pi F := by
    rw [← smul_eq_mul, ← integral_indicator_const (9/10:ℝ) hA]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (Set.indicator_nonneg (fun _ _ => by norm_num))) hi
    refine Filter.Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv]
      apply le_trans _ (prod_gap (fun i => g (v i)) (fun _ => unit_mem b ht _) _)
      have hs : (∑ i, g (v i)) ≤ 1/10 := by
        unfold g unitCost
        rw [← Finset.sum_div,div_le_iff₀ ht]
        apply le_trans (Finset.sum_le_sum (fun i _ => min_le_left _ _))
        unfold A at hv
        change (if b then positiveTotal v else negativeTotal v) < _ at hv
        cases b <;> simp [positiveTotal,negativeTotal] at hv ⊢ <;> linarith
      linarith
    · rw [Set.indicator_of_notMem hv]
      exact Finset.prod_nonneg fun _ _ => (hu _).1
  have hu' (i : ι) : (∫ x, 1-g x ∂F i) = 1 - ∫ x, g x ∂F i := by
    rw [integral_sub (integrable_const _) (unit_int _ b ht)]; simp [g]
  rw [integral_fintype_prod_eq_prod (fun _ x => 1-g x)] at bound
  simp_rw [hu'] at bound
  have hprod : (∏ i, (1 - ∫ x, g x ∂F i)) ≤ Real.exp (-5/3) := by
    have hm : (5:ℝ)/3 ≤ ∑ i, ∫ x, g x ∂F i := by
      have hn : 0 ≤ t * ∑ i, ∫ x, g x ∂F i := mul_nonneg ht.le
        (Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => (unit_mem b ht _).1))
      rw [censor_eq F hF b ht, ENNReal.ofReal_le_ofReal_iff hn] at he
      exact le_of_mul_le_mul_left (by unfold g; linarith) ht
    refine le_trans ?_ (Real.exp_le_exp.mpr (show (∑ i, -(∫ x, g x ∂F i)) ≤ -5/3 by
      rw [Finset.sum_neg_distrib]; linarith))
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => by linarith [Real.add_one_le_exp (-(∫ x, g x ∂F i))])
    rw [← hu']; exact integral_nonneg fun x => (hu x).1
  have he3 : Real.exp (-5/3) ≤ 3/10 := by
    have hx := Real.add_one_le_exp (5/6)
    rw [show (-5:ℝ)/3 = -(5/6+5/6) by norm_num, Real.exp_neg, Real.exp_add,
      inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    nlinarith
  change (Measure.pi F).real A ≤ _
  linarith

private lemma censor_choice (F : Marginals ι) (hF : ProbabilityMarginals F) {t : ℝ} (ht : 0 < t)
    (hsmall : benchmark (productLaw F) < ENNReal.ofReal (t/40)) :
    ¬ (ENNReal.ofReal (5*t/3) ≤ censoredExpectation F true t ∧
       ENNReal.ofReal (5*t/3) ≤ censoredExpectation F false t) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have : IsProbabilityMeasure (productLaw F) := by unfold productLaw; infer_instance
  rintro ⟨ha,hb⟩
  let A := {v : Values ι | t/10 ≤ positiveTotal v ∧ t/10 ≤ negativeTotal v}
  have hm : MeasurableSet A := by unfold A positiveTotal negativeTotal; measurability
  have hp : (1:ℝ)/3 ≤ (productLaw F).real A := by
    have hu : Aᶜ = {v | positiveTotal v < t/10} ∪ {v | negativeTotal v < t/10} := by
      ext; simp [A]; grind
    have he := measureReal_compl (μ := productLaw F) hm
    rw [hu] at he
    have h1 : (productLaw F).real Set.univ = 1 := by simp [measureReal_def]
    have hm1 : (productLaw F).real {v | positiveTotal v < t/10} ≤ 1/3 := censor_tail F hF true ht ha
    have hm2 : (productLaw F).real {v | negativeTotal v < t/10} ≤ 1/3 := censor_tail F hF false ht hb
    linarith [measureReal_union_le (μ := productLaw F) {v | positiveTotal v < t/10} {v | negativeTotal v < t/10}]
  apply hsmall.not_ge
  refine le_max_of_le_right (le_iSup_of_le (t/10) (le_iSup_of_le (by positivity : 0 ≤ t/10) ?_))
  change ENNReal.ofReal _ ≤ _ * productLaw F A
  rw [← ENNReal.ofReal_toReal (measure_ne_top (productLaw F) A), ← measureReal_def,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ t/10)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hp ht.le])

variable [DecidableEq ι]

private lemma positive_sum (F : Marginals ι) (hF : ProbabilityMarginals F) (g : ι → ℝ≥0∞) :
    signExpectation F (fun S => ∑ i ∈ S,g i) ≤ ∑ i, F i (Set.Ioi 0) * g i := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  unfold signExpectation
  rw [Finset.powerset_univ]
  have he (S : Finset ι) : (∑ i ∈ S,g i) = ∑ i, if i ∈ S then g i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  let G := (Set.Ioi (0:ℝ)).indicator (fun _ => g i)
  have hm : Measurable G := measurable_const.indicator measurableSet_Ioi
  have hfull : (∫⁻ v, G (v i) ∂Measure.pi F) = F i (Set.Ioi 0) * g i := by
    rw [(measurePreserving_eval F i).lintegral_comp hm, lintegral_indicator_const measurableSet_Ioi, mul_comm]
  refine le_trans ?_ ((sign_sum_le F (fun v => G (v i))).trans hfull.le)
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [if_pos hi, sign_eq, ← Measure.pi_pi, mul_comm, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun j _ => sideMeas S j))]
      with v hv
    have h0 : 0 < v i := (sign_mem (S := S) (v := v) (fun j => hv j (Set.mem_univ _)) i).1 hi
    exact (Set.indicator_of_mem (show v i ∈ Set.Ioi (0:ℝ) from h0) (fun _ => g i)).ge
  · rw [if_neg hi, mul_zero]; exact bot_le

private lemma core_tail_est (F : Marginals ι) (hF : ProbabilityMarginals F) {t : ℝ} (ht : 0 < t)
    (he : censoredExpectation F true t < ENNReal.ofReal (5*t/3)) :
    signExpectation F (uPlus F t) ≤ ENNReal.ofReal (5*t/3) ∧
    signExpectation F (tailsPlus F t) ≤ (5/3:ℝ≥0∞) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have eq : censoredExpectation F true t =
      ∑ i, ∫⁻ x, ENNReal.ofReal (min (max x 0) t) ∂F i := by
    rw [censor_eq F hF true ht, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le
        (integral_nonneg (fun x => (unit_mem true ht x).1)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((unit_int (F i) true ht).const_mul t)
      (Filter.Eventually.of_forall fun x => mul_nonneg ht.le (unit_mem true ht x).1)]
    exact lintegral_congr fun x => by simp only [unitCost, ↓reduceIte]; field_simp
  have hb := he.le
  rw [eq] at hb
  constructor
  · refine le_trans (positive_sum F hF (fun i => coreMean (positiveBranch (F i)) t)) (le_trans ?_ hb)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [coreMean, positiveBranch, ← smul_eq_mul, ← lintegral_smul_measure, cond_scale]
    refine le_trans ?_ (lintegral_mono_set (μ := F i) (f := fun x => ENNReal.ofReal (min (max x 0) t)) (Set.subset_univ (Set.Ioi (0:ℝ))) |>.trans (by rw [Measure.restrict_univ]))
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    split_ifs with h
    · exact le_min (le_max_left _ _) h
    · exact le_min (le_max_right _ _) ht.le
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
    have hscale : ENNReal.ofReal t * (5/3:ℝ≥0∞) = ENNReal.ofReal (5*t/3) := by
      rw [show 5*t/3 = t*(5/3) by ring, ENNReal.ofReal_mul ht.le,
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<3)]; norm_num
    rw [hscale]
    refine le_trans (mul_le_mul_right (positive_sum F hF (fun i => tailProbability (positiveBranch (F i)) t)) _)
      (le_trans ?_ hb)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tailProbability, positiveBranch, ← smul_eq_mul (F i (Set.Ioi 0)), ← Measure.smul_apply, cond_scale,
      Measure.restrict_apply measurableSet_Ioi, Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi ht.le),
      ← lintegral_indicator_const measurableSet_Ioi]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Set.Ioi t
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (le_min ((Set.mem_Ioi.mp hx).le.trans (le_max_left _ _)) le_rfl)
    · rw [Set.indicator_of_notMem hx]; exact bot_le

private lemma choose_cap {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Θ : ℝ, 0 < Θ ∧ ENNReal.ofReal Θ = 40 * (benchmark (productLaw F) + ENNReal.ofReal ε) ∧
      ¬ (ENNReal.ofReal (5 * Θ / 3) ≤ censoredExpectation F true Θ ∧
         ENNReal.ofReal (5 * Θ / 3) ≤ censoredExpectation F false Θ) ∧
      ∃ flip : Bool, let G := if flip then reflectedMarginals F else F
        censoredExpectation G true Θ < ENNReal.ofReal (5 * Θ / 3) ∧
        signExpectation G (uPlus G Θ) ≤ ENNReal.ofReal (5 * Θ / 3) ∧
        signExpectation G (tailsPlus G Θ) ≤ (5 / 3 : ℝ≥0∞) := by
  have hb := finite_bench F hF
  let A := benchmark (productLaw F) + ENNReal.ofReal ε
  have ha : A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hb,ENNReal.ofReal_ne_top⟩
  have hp : 0 < A := (ENNReal.ofReal_pos.mpr hε).trans_le (le_add_left le_rfl)
  let t := 40 * A.toReal
  have ht : 0 < t := mul_pos (by norm_num) (ENNReal.toReal_pos hp.ne' ha)
  have he : ENNReal.ofReal t = 40*A := by
    unfold t
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤40), ENNReal.ofReal_toReal ha]; norm_num
  have hf : benchmark (productLaw F) < ENNReal.ofReal (t/40) := by
    rw [show t/40 = A.toReal by unfold t; ring, ENNReal.ofReal_toReal ha]
    exact ENNReal.lt_add_right hb (ENNReal.ofReal_pos.mpr hε).ne'
  have hc := censor_choice F hF.1 ht hf
  refine ⟨t,ht,he,hc,?_⟩
  by_cases h : censoredExpectation F true t < ENNReal.ofReal (5*t/3)
  · exact ⟨false, h, core_tail_est F hF.1 ht h⟩
  have hn : censoredExpectation F false t < ENNReal.ofReal (5*t/3) :=
    lt_of_not_ge fun h' => hc ⟨le_of_not_gt h,h'⟩
  have hm : Measurable (fun v : Values (Fin Q) => ENNReal.ofReal (censoredTotal true t v)) := by
    simp only [censoredTotal, ↓reduceIte]; fun_prop
  have heq : censoredExpectation (reflectedMarginals F) true t = censoredExpectation F false t := by
    rw [censoredExpectation, reflect_law F hF.1, lintegral_map hm (by fun_prop)]
    rfl
  rw [← heq] at hn
  exact ⟨true, hn, core_tail_est _ (reflect_prob F hF.1) ht hn⟩


end

section
section
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

private lemma prod_bernoulli (a u v : ι → ℝ) :
    (∑ S : Finset ι, wt a S * (∏ i, if i ∈ S then u i else v i)) =
      ∏ i, (a i * u i + (1-a i)*v i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [wt, ← Finset.prod_mul_distrib]
  have he : (∏ i, (if i ∈ S then a i else 1-a i) * (if i ∈ S then u i else v i)) =
      ∏ i, if i ∈ S then a i*u i else (1-a i)*v i := by
    exact Finset.prod_congr rfl fun i _ => by split <;> rfl
  rw [he, Finset.prod_ite]
  have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [h1,h2]

private lemma union_law (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a (fun S => cubeExpectation a (fun T => F (S ∪ T))) =
      cubeExpectation (fun i => a i + (1-a i)*a i) F := by
  have mass (U : Finset ι) :
      (∑ S : Finset ι, wt a S * ∑ T : Finset ι, wt a T * (if S ∪ T = U then 1 else 0)) =
        wt (fun i => a i + (1-a i)*a i) U := by
    let u (i : ι) : ℝ := if i ∈ U then 1 else 0
    let v (i : ι) : ℝ := if i ∈ U then a i else 1-a i
    have sub (S : Finset ι) : (∑ T : Finset ι, wt a T * (if S ∪ T = U then 1 else 0)) =
        ∏ i, if i ∈ S then u i else v i := by
      let z (i : ι) := if i ∈ S then u i else 1-u i
      have ht (T : Finset ι) : (if S ∪ T = U then (1:ℝ) else 0) =
          ∏ i, if i ∈ T then u i else z i := by
        rw [← show (∏ i : ι, if (i ∈ S ∪ T ↔ i ∈ U) then (1:ℝ) else 0) =
            (if S ∪ T = U then 1 else 0) by
          rw [Finset.prod_boole]; simp only [Finset.mem_univ, forall_const, Finset.ext_iff]]
        exact Finset.prod_congr rfl fun i _ => by
          by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> by_cases hk : i ∈ U <;> simp [hi,hj,hk,u,z]
      simp_rw [ht]
      rw [prod_bernoulli]
      exact Finset.prod_congr rfl fun i _ => by
        by_cases hi : i ∈ S <;> by_cases hj : i ∈ U <;> simp [hi,hj,u,v,z] <;> ring
    simp_rw [sub]
    rw [prod_bernoulli, wt]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ U <;> simp [hi,u,v] <;> ring
  simp only [cube_eq]
  simp_rw [← mass]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun U S : Finset ι => wt a S * ∑ T : Finset ι, wt a T * ((if S ∪ T = U then 1 else 0) * F U))]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun U T : Finset ι => wt a T * ((if S ∪ T = U then 1 else 0) * F U))]
  simp [ite_mul, mul_ite]

private lemma tilt_bound (a m : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i, (1-a i)*m i = 4)
    (F : Finset ι → ℝ) (hF : ∀ S, 0 ≤ F S) (hM : Monotone F)
    (hsub : NonmonotoneSubmod.Shared.Submodular F) :
    (∑ S : Finset ι, wt a S * F S * ∏ i, if i ∈ S then 1 else 1-m i/2) ≤
      Real.exp (-2) * (2 * cubeExpectation a F) := by
  let c (i : ι) := 1 - (1-a i)*m i/2
  let b (i : ι) := a i / c i
  let d (i : ι) := a i + (1-a i)*a i
  have hc (i : ι) : (1+a i)/2 ≤ c i := by
    unfold c
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr (ha i).2) (hm i).2]
  have hc0 (i : ι) : 0 < c i := by linarith [hc i, (ha i).1]
  have hd (i : ι) : d i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold d
    constructor
    · exact add_nonneg (ha i).1 (mul_nonneg (sub_nonneg.mpr (ha i).2) (ha i).1)
    · nlinarith [sq_nonneg (1-a i)]
  have hbd (i : ι) : b i ≤ d i := by
    apply (div_le_iff₀ (hc0 i)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc i) (hd i).1)
    unfold d
    nlinarith [mul_nonneg (sq_nonneg (a i)) (sub_nonneg.mpr (ha i).2)]
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ha i).1 (hc0 i).le, (hbd i).trans (hd i).2⟩
  have union : cubeExpectation d F ≤ 2 * cubeExpectation a F := by
    unfold d
    rw [← union_law, two_mul]
    have add (S : Finset ι) : cubeExpectation a (fun T => F (S ∪ T)) ≤ F S + cubeExpectation a F := by
      have hconst : cubeExpectation a (fun _ => F S) = F S := by
        rw [cube_eq, ← Finset.sum_mul]
        have h := cube_one a
        simp only [cube_eq, mul_one] at h
        rw [h, one_mul]
      conv_rhs => lhs; rw [← hconst]
      rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [hsub S T, hF (S ∩ T)]) (wt_nonneg ha T)
    calc
      _ ≤ ∑ S, wt a S * (F S + cubeExpectation a F) := by
        rw [cube_eq]
        exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (add S) (wt_nonneg ha S)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have h := cube_one a
        simp only [cube_eq, mul_one] at h
        rw [h, one_mul, ← cube_eq]
  have hprod : (∏ i, c i) ≤ Real.exp (-2) := by
    have h : ∑ i, -((1 - a i) * m i) / 2 = -2 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, hsum]; norm_num
    rw [← h, Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => (hc0 i).le) fun i _ => by
      unfold c
      linarith [Real.add_one_le_exp (-((1 - a i) * m i) / 2)]
  calc
    _ = (∏ i, c i) * cubeExpectation b F := by
      rw [cube_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mul_right_comm, ← mul_assoc, wt, wt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [if_pos hi, mul_one, b]
        field_simp [(hc0 i).ne']
      · simp only [if_neg hi, b, mul_sub, mul_one]
        have he : c i * (a i / c i) = a i := by field_simp [(hc0 i).ne']
        rw [he]; unfold c; ring
    _ ≤ _ := by
      have hn : 0 ≤ cubeExpectation b F := by
        rw [cube_eq]; exact Finset.sum_nonneg fun S _ => mul_nonneg (wt_nonneg hb S) (hF S)
      exact mul_le_mul hprod ((cube_mono b d hb hd hbd F hM).trans union) hn (Real.exp_pos _).le

private lemma prod_lower (u : ι → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (U : Finset ι) :
    1 - (∑ i ∈ U, u i) / 2 ≤ ∏ i ∈ U, (1-u i/2) := by
  induction U using Finset.induction_on with
  | empty => norm_num
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ i ∈ U, u i := Finset.sum_nonneg fun j _ => (hu j).1
    have hp : 0 ≤ 1 - u i / 2 := by linarith [(hu i).2]
    nlinarith [mul_le_mul_of_nonneg_left ih hp, mul_nonneg hs (hu i).1]

private lemma fail_bound (D : Marginals ι) (hD : nonnegativeLaws D) {t : ℝ} (ht : 0 < t)
    (u : ℝ → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ x : ℝ, 0 ≤ x → u x = min x t / t)
    (hm : Measurable u) (S : Finset ι) :
    1 - 2 * (∏ i, if i ∈ S then 1 else 1-(∫ x, u x ∂D i)/2) ≤
      (productLaw D).real {w | t ≤ ∑ i ∈ Finset.univ \ S, min (w i) t} := by
  have : ∀ i, IsProbabilityMeasure (D i) := hD.1
  let A := {w : Values ι | t ≤ ∑ i ∈ Finset.univ \ S, min (w i) t}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  let g (i : ι) (x : ℝ) := if i ∈ S then (1:ℝ) else 1-u x/2
  have hg (i : ι) (x : ℝ) : g i x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold g
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · constructor <;> linarith [(hu x).1, (hu x).2]
  have hgm (i : ι) : Measurable (g i) := by
    unfold g; split_ifs <;> fun_prop
  have hprod (w : Values ι) : (∏ i, g i (w i)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun i _ => (hg i _).1,
     Finset.prod_le_one (fun i _ => (hg i _).1) (fun i _ => (hg i _).2)⟩
  have hgi : Integrable (fun w : Values ι => ∏ i, g i (w i)) (Measure.pi D) := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hprod w).1]; exact (hprod w).2
  have hae : ∀ᵐ w ∂Measure.pi D, ∀ i, 0 ≤ w i := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval D i).ae (show ∀ᵐ x ∂D i, 0 ≤ x by
      simpa [ae_iff, Set.Iio] using hD.2 i)
  have bound : (∫ w, Aᶜ.indicator (1 : Values ι → ℝ) w ∂Measure.pi D) ≤
      ∫ w, 2 * ∏ i, g i (w i) ∂Measure.pi D := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (Set.indicator_nonneg
      (fun _ _ => zero_le_one))) (hgi.const_mul 2)
    filter_upwards [hae] with w hw
    by_cases h : w ∈ Aᶜ
    · rw [Set.indicator_of_mem h]
      have hsum : (∑ i ∈ Finset.univ \ S, u (w i)) < 1 := by
        simp_rw [show ∀ i, u (w i) = min (w i) t / t from fun i => hu' _ (hw i)]
        rw [← Finset.sum_div, div_lt_one ht]
        exact lt_of_not_ge h
      have hfac : (∏ i, g i (w i)) = ∏ i ∈ Finset.univ \ S, (1 - u (w i)/2) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S) (f := fun i => g i (w i)),
          Finset.prod_eq_one (s := S) (f := fun i => g i (w i)) (fun i hi => by simp [g,hi]), mul_one]
        exact Finset.prod_congr rfl fun i hi => by simp [g, (Finset.mem_sdiff.mp hi).2]
      rw [hfac]
      linarith [prod_lower (fun i => u (w i)) (fun _ => hu _) (Finset.univ \ S)]
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (by norm_num) (hprod w).1
  have int (i : ι) : (∫ x, g i x ∂D i) = if i ∈ S then 1 else 1-(∫ x, u x ∂D i)/2 := by
    have hi : Integrable u (D i) := Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]; exact (hu x).2)
    by_cases h : i ∈ S
    · simp [g,h]
    simp only [g, if_neg h, integral_sub (integrable_const (1:ℝ)) (hi.div_const 2), integral_div]
    simp
  rw [integral_indicator_one hA.compl, measureReal_compl hA, integral_const_mul,
    integral_fintype_prod_eq_prod g] at bound
  simp_rw [int] at bound
  have h1 : (Measure.pi D).real Set.univ = 1 := by simp [measureReal_def]
  rw [h1] at bound
  change _ ≤ (Measure.pi D).real A
  linarith

private lemma fair_enn (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, 1 / 2 ≤ a i) (r : ι → ℝ≥0∞) :
    1 / 2 ≤ cubeExpectation a (fun S => if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0) := by
  let b (_ : ι) : ℝ := 1 / 2
  let F (S : Finset ι) : ℝ := if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0
  have hm : Monotone F := by
    intro S T hst
    unfold F
    have hsum : (∑ i ∈ S, r i) ≤ ∑ i ∈ T, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => bot_le
    split_ifs with h h' <;> norm_num
    exact h' (h.trans hsum)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by norm_num [b]
  refine le_trans ?_ (cube_mono b a hb ha hf F hm)
  have hc : cubeExpectation b (fun S => F Sᶜ) = cubeExpectation b F := by
    simpa only [b, show (1:ℝ)-1/2 = 1/2 by norm_num] using complement_cube b F
  have hpair (S : Finset ι) : 1 ≤ F S + F Sᶜ := by
    have h : (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i ∨ (∑ i, r i) / 2 ≤ ∑ i ∈ Sᶜ, r i := by
      rcases le_total (∑ i ∈ S, r i) (∑ i ∈ Sᶜ, r i) with h | h
      · right
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add h le_rfl)
      · left
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add le_rfl h)
    unfold F
    rcases h with h | h <;> rw [if_pos h] <;> split <;> norm_num
  have hp : cubeExpectation b (fun _ => 1) ≤ cubeExpectation b F + cubeExpectation b (fun S => F Sᶜ) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpair S) (wt_nonneg hb S)
  rw [hc, cube_one] at hp
  linarith


private lemma agg  (W : Marginals (ι)) (hW : nonnegativeLaws W)
    (hhalf : ∀ i, HalfTail (W i)) :
    (1 / 2 : ℝ≥0∞) ≤ productLaw W {v | (∑ i, scalarRevenue (W i)) / 2 ≤ ENNReal.ofReal (∑ i, v i)} := by
  have : ∀ i, IsProbabilityMeasure (W i) := hW.1
  let r (i : ι) := scalarRevenue (W i)
  let A (i : ι) := {x : ℝ | r i ≤ ENNReal.ofReal x}
  have hm (i : ι) : MeasurableSet (A i) := measurableSet_le measurable_const measurable_id.ennreal_ofReal
  let p (i : ι) := (W i).real (A i)
  have hp (i : ι) : p i ∈ Set.Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hh (i : ι) : 1 / 2 ≤ p i := by
    have ht := ENNReal.toReal_mono (measure_ne_top (W i) _) (hhalf i)
    norm_num [ENNReal.toReal_div] at ht
    exact ht
  let B (S : Finset (ι)) := Set.univ.pi (fun i => if i ∈ S then A i else (A i)ᶜ)
  have hmB (S : Finset (ι)) : MeasurableSet (B S) := by
    refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
    split; exact hm i; exact (hm i).compl
  have mem (v : Values (ι)) (S : Finset (ι)) (h : v ∈ B S) (i : ι) :
      i ∈ S ↔ v i ∈ A i := by
    have hi := h i (Set.mem_univ i)
    by_cases hmem : i ∈ S <;> simp [hmem] at hi ⊢ <;> exact hi
  have hprob (S : Finset (ι)) : (Measure.pi W).real (B S) = wt p S := by
    unfold B
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, p, measureReal_def]
    · rw [if_neg hi, if_neg hi, ← measureReal_def, measureReal_compl (hm i)]
      simp [p, measureReal_def]
  let T := Finset.univ.filter (fun S : Finset (ι) => (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i)
  have hd : (↑T : Set (Finset (ι))).PairwiseDisjoint B := by
    intro S _ U _ hne
    exact Set.disjoint_left.mpr fun v hv hu => hne (Finset.ext fun i => (mem v S hv i).trans (mem v U hu i).symm)
  have hmass : 1 / 2 ≤ (Measure.pi W).real (⋃ S ∈ T, B S) := by
    rw [measureReal_biUnion_finset hd (fun S _ => hmB S)]
    simp only [hprob, T, Finset.sum_filter]
    simpa [cube_eq, mul_ite] using fair_enn p hp hh r
  have hae : ∀ᵐ v ∂Measure.pi W, ∀ i, 0 ≤ v i := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.quasiMeasurePreserving_eval W i).ae (show ∀ᵐ x ∂W i, 0 ≤ x by
      simpa [ae_iff, Set.Iio] using hW.2 i)
  refine le_trans ?_ (measure_mono_ae (μ := Measure.pi W) (s := ⋃ S ∈ T, B S) ?_)
  · apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
    norm_num [ENNReal.toReal_div]
    exact hmass
  filter_upwards [hae] with v hv hvB
  obtain ⟨S, hS, hvS⟩ := Set.mem_iUnion₂.mp hvB
  change (∑ i, r i) / 2 ≤ ENNReal.ofReal (∑ i, v i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hv i)]
  exact (Finset.mem_filter.mp hS).2.trans ((Finset.sum_le_sum fun i hi => show r i ≤ ENNReal.ofReal (v i) from (mem v S hvS i).mp hi).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => bot_le)))

end

private lemma neg_cond {D : Measure ℝ} [IsProbabilityMeasure D] (h : D (Set.Iio 0) ≠ 0) :
    IsProbabilityMeasure (negativeBranch D) ∧ (∀ᵐ x ∂negativeBranch D, 0 < x) := by
  have := probability_cond h
  refine ⟨Measure.isProbabilityMeasure_map (by fun_prop),?_⟩
  rw [negativeBranch,ae_map_iff (by fun_prop) measurableSet_Ioi]
  simp only [neg_pos]
  change Set.Iio (0:ℝ) ∈ ae (conditionalLaw D (Set.Iio 0))
  rw [mem_ae_iff,conditionalLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Iio.compl]
  simp [show Set.Ici (0:ℝ) ∩ Set.Iio 0 = ∅ by ext; simp]

private def avg (D : Measure ℝ) (t : ℝ) := ∫ x, unitCost true t x ∂negativeBranch D

private lemma avg_data (D : Measure ℝ) [IsProbabilityMeasure D] {t : ℝ} (ht : 0 < t) :
    avg D t ∈ Set.Icc (0:ℝ) 1 ∧ cappedMean (negativeBranch D) t = ENNReal.ofReal (t * avg D t) ∧
    coreMean (negativeBranch D) t ≤ ENNReal.ofReal (t * avg D t) ∧
    tailProbability (negativeBranch D) t ≤ ENNReal.ofReal (avg D t) := by
  by_cases h : D (Set.Iio 0) = 0
  · simp [avg,cappedMean,coreMean,tailProbability,negativeBranch,conditionalLaw,Measure.restrict_eq_zero.mpr h]
  obtain ⟨hprob,hae⟩ := neg_cond h
  have hm : avg D t ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun x => (unit_mem true ht x).1), ?_⟩
    simpa [avg] using integral_mono (unit_int (negativeBranch D) true ht) (integrable_const (1:ℝ))
      (fun x => (unit_mem true ht x).2)
  have eq : cappedMean (negativeBranch D) t = ENNReal.ofReal (t * avg D t) := by
    unfold avg
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((unit_int (negativeBranch D) true ht).const_mul t)
      (Filter.Eventually.of_forall fun x => mul_nonneg ht.le (unit_mem true ht x).1)]
    apply lintegral_congr_ae
    filter_upwards [hae] with x hx
    simp only [unitCost,↓reduceIte,max_eq_left hx.le]
    field_simp
  refine ⟨hm,eq,?_,?_⟩
  · rw [← eq]
    apply lintegral_mono
    intro x
    by_cases hx : x ≤ t
    · simp [hx,min_eq_left hx]
    · simp [hx]
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
    rw [← ENNReal.ofReal_mul ht.le,← eq,tailProbability,← lintegral_indicator_const measurableSet_Ioi]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Set.Ioi t
    · simp [hx,min_eq_right (Set.mem_Ioi.mp hx).le]
    rw [Set.indicator_of_notMem hx]; exact bot_le

private lemma threshold {ι : Type} [Fintype ι] (F : Marginals ι) (hF : ProbabilityMarginals F)
    (hl : 4 < lambda F) : ∃ t : ℝ, 0 < t ∧ ∑ i, negativeProbability (F i)*avg (F i) t = 4 := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let b (i : ι) := negativeProbability (F i)
  let G (t : ℝ) := ∑ i, b i * avg (F i) t
  have hb : 4 < ∑ i, b i := hl.trans_le (Finset.sum_le_sum fun i _ => by
    split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg)
  have fi (i : ι) : IsFiniteMeasure (negativeBranch (F i)) := by
    by_cases h : F i (Set.Iio 0) = 0
    · simp [negativeBranch,conditionalLaw,Measure.restrict_eq_zero.mpr h]; infer_instance
    have := (neg_cond h).1
    infer_instance
  have meas (i : ι) (t : ℝ) : AEStronglyMeasurable (unitCost true t) (negativeBranch (F i)) := by
    apply Measurable.aestronglyMeasurable
    unfold unitCost; simp only [↓reduceIte]; fun_prop
  have bound (i : ι) (t : ℝ) (ht : t ∈ Set.Ioi (0:ℝ)) :
      ∀ᵐ x ∂negativeBranch (F i), ‖unitCost true t x‖ ≤ (1:ℝ) := by
    exact Filter.Eventually.of_forall fun x => by
      have hx := unit_mem true (Set.mem_Ioi.mp ht) x
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
  have cont : ContinuousOn G (Set.Ioi (0:ℝ)) := by
    refine continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul ?_)
    apply continuousOn_of_dominated (F := unitCost true) (fun t _ => meas i t) (bound i) (integrable_const 1)
    refine Filter.Eventually.of_forall fun x => ?_
    exact (continuous_const.min continuous_id).continuousOn.div continuousOn_id fun y hy => (Set.mem_Ioi.mp hy).ne'
  have lo : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (∑ i, b i)) := by
    refine tendsto_finsetSum _ (fun i _ => ?_)
    by_cases h : F i (Set.Iio 0) = 0
    · simp [b,negativeProbability,h]
    obtain ⟨hp,hae⟩ := neg_cond h
    have hd : Tendsto (avg (F i)) (𝓝[>] (0:ℝ)) (𝓝 (∫ _x, (1:ℝ) ∂negativeBranch (F i))) := by
      refine tendsto_integral_filter_of_dominated_convergence (F:=unitCost true) (fun _ => 1)
        (Filter.Eventually.of_forall (meas i)) (Filter.Eventually.mono self_mem_nhdsWithin (bound i)) (integrable_const _) ?_
      filter_upwards [hae] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hx] with t ht
      simp [unitCost,max_eq_left hx.le,min_eq_right ht.2.le,ht.1.ne']
    simpa using hd.const_mul (b i)
  have hi : Tendsto G atTop (𝓝 0) := by
    have hi' (i : ι) : Tendsto (avg (F i)) atTop (𝓝 0) := by
      have h : Tendsto (avg (F i)) atTop (𝓝 (∫ _x, (0:ℝ) ∂negativeBranch (F i))) := by
        refine tendsto_integral_filter_of_dominated_convergence (F:=unitCost true) (fun _ => 1)
          (Filter.Eventually.of_forall (meas i)) ((eventually_gt_atTop 0).mono (bound i)) (integrable_const _) ?_
        refine Filter.Eventually.of_forall fun x => ?_
        apply (tendsto_const_nhds (x:=max x 0) |>.div_atTop tendsto_id).congr'
        filter_upwards [eventually_ge_atTop (max x 0)] with t ht
        simp [unitCost,min_eq_left ht]
      simpa using h
    have he := tendsto_finsetSum (f := fun i t => b i * avg (F i) t)
      (a := fun i => b i * 0) Finset.univ (fun i _ => (hi' i).const_mul (b i))
    simpa [G] using he
  obtain ⟨x,hx,hx'⟩ := ((hi.eventually_lt_const (show (0:ℝ)<4 by norm_num)).and (eventually_gt_atTop 0)).exists
  obtain ⟨y,hy,hy'⟩ := ((lo.eventually_const_lt hb).and self_mem_nhdsWithin).exists
  exact isPreconnected_Ioi.intermediate_value hx' hy' cont (show (4:ℝ) ∈ Set.Icc (G x) (G y) from ⟨hx.le,hy.le⟩)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma neg_cov (a w : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (G : Finset ι → ℝ) (hg : Monotone G) :
    cubeExpectation a (fun S => countNegative w S * G S) ≤
      (∑ i,w i*(1-a i)) * cubeExpectation a G := by
  have he : cubeExpectation a (fun S => countNegative w S * G S) +
      cubeExpectation a (fun S => countPositive w S * G S) = (∑ i,w i) * cubeExpectation a G := by
    rw [cube_eq,cube_eq,cube_eq,← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_add,← add_mul,countNegative,countPositive,Finset.sum_sdiff (Finset.subset_univ _)]
    ring
  rw [covariance] at he
  have h0 : 0 ≤ cubeExpectation a (fun S => ∑ i ∈ S, w i * (1-a i) * (G S - G (S.erase i))) := by
    rw [cube_eq]
    exact Finset.sum_nonneg fun S _ => mul_nonneg (wt_nonneg ha S) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hw i) (sub_nonneg.mpr (ha i).2)) (sub_nonneg.mpr (hg (Finset.erase_subset _ _))))
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  linarith

private def clipA (r : ι → ℝ) (t : ℝ) (S : Finset ι) := min (countPositive r S) (4*t)

private lemma clip_data (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (t : ℝ) :
    Monotone (clipA r t) ∧ NonmonotoneSubmod.Shared.Submodular (clipA r t) := by
  have hm : Monotone (countPositive r) := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h
    (fun i _ _ => hr i)
  refine ⟨fun _ _ h => min_le_min (hm h) le_rfl, ?_⟩
  intro S T
  unfold clipA
  have ha : countPositive r (S ∪ T) + countPositive r (S ∩ T) =
      countPositive r S + countPositive r T := Finset.sum_union_inter
  by_cases hs : countPositive r S ≤ 4*t
  · rw [min_eq_left hs]
    rcases le_total (countPositive r T) (4*t) with h | h
    · rw [min_eq_left h]; exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ha.le
    rw [min_eq_right h, add_comm (countPositive r S)]
    exact add_le_add (min_le_right _ _) ((min_le_left _ _).trans (hm Finset.inter_subset_left))
  rw [min_eq_right (le_of_not_ge hs)]
  exact add_le_add (min_le_right _ _) (min_le_min (hm Finset.inter_subset_right) le_rfl)

private lemma compare_min (a r m : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, 0 ≤ r i) (hm : ∀ i, 0 ≤ m i) {t : ℝ} (ht : 0 < t)
    (hs : (∑ i,(1-a i)*m i) = 4) :
    cubeExpectation a (fun S => min (countPositive r S) (countNegative (fun i => t*m i) S)) ≤
      cubeExpectation a (clipA r t) := by
  let G (S : Finset ι) : ℝ := if 4*t ≤ countPositive r S then 1 else 0
  have hg : Monotone G := by
    intro S T h
    have hle : countPositive r S ≤ countPositive r T :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hr i)
    unfold G; split_ifs <;> linarith
  have hc := neg_cov a (fun i => t*m i) ha (fun i => mul_nonneg ht.le (hm i)) G hg
  have he : (∑ i,t*m i*(1-a i)) = 4*t := by
    rw [← hs, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at hc
  apply le_of_add_le_add_right (a := 4*t*cubeExpectation a G)
  apply le_trans _ (add_le_add le_rfl hc)
  rw [cube_eq,cube_eq,cube_eq,cube_eq,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_left_comm (4*t), ← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg ha S)
  unfold G clipA
  split_ifs with h
  · rw [min_eq_right h]; linarith [min_le_right (countPositive r S) (countNegative (fun i => t*m i) S)]
  rw [min_eq_left (le_of_not_ge h)];simpa using min_le_left (countPositive r S) (countNegative (fun i => t*m i) S)

private lemma charged (S : Finset ι) (p v : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i ∈ S,p i) + (∑ i ∈ Finset.univ \ S,v i) ≤ 0) :
    (∑ i ∈ S,post (p i) (v i)) ≤ ENNReal.ofReal (menuPayment false (activation p) v) := by
  classical
  obtain ⟨e,he,ue,pe,be⟩ := winner false ⟨_, (valid_activation hp).1.1⟩ v
  let T := Finset.univ.filter fun i => p i ≤ v i
  let a : Values ι := fun i => if i ∈ T then 1 else 0
  let q := ∑ i ∈ T, p i
  have hentry : (a,q) ∈ activation p := Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨T, Finset.mem_powerset.mpr (Finset.subset_univ _), by
      apply Prod.ext
      · funext i; by_cases hi : i ∈ T <;> simp [a,hi]
      · rfl⟩)
  have util (R : Finset ι) : payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) =
      ∑ i, if i ∈ R then v i - p i else 0 := by
    simp [payoff, dot, mul_ite, Finset.sum_ite_mem, Finset.sum_sub_distrib]
  have ha : payoff false v (a,q) = ∑ i, max (v i-p i) 0 := by
    rw [show payoff false v (a,q) = _ from util T]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i ≤ v i
    · simp [T,h,max_eq_left (sub_nonneg.mpr h)]
    · simp [T,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have h0 : 0 ≤ payoff false v (a,q) := by
    rw [ha]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h1 : (∑ i, v i) ≤ payoff false v (a,q) := by
    rw [ha]
    have hS : (∑ i ∈ S,v i) - (∑ i ∈ S,p i) ≤ ∑ i,max (v i-p i) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact le_trans (Finset.sum_le_sum fun i _ => le_max_left _ _) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (fun i _ _ => le_max_right _ _))
    linarith [Finset.sum_sdiff (Finset.subset_univ S) (f:=v)]
  have hbest : payoff false v e ≤ payoff false v (a,q) := by
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨R,_,rfl⟩ | rfl | rfl
    · rw [ha]
      convert (show payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) ≤
          ∑ i, max (v i-p i) 0 from ?_) using 1
      · congr 2; funext i; by_cases hi : i ∈ R <;> simp [hi]
      rw [util R]
      exact Finset.sum_le_sum fun i _ => by split; exact le_max_left _ _; exact le_max_right _ _
    · simpa [payoff,dot] using h0
    · simpa [payoff,dot] using h1
  rw [← pe]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((be _ hentry).2 (le_antisymm (be _ hentry).1 hbest)))
  change _ ≤ ENNReal.ofReal (∑ i ∈ T,p i)
  have he' (i : ι) : post (p i) (v i) = if i ∈ T then ENNReal.ofReal (p i) else 0 := by
    simp [post,Set.indicator,T]
  simp_rw [he']
  rw [Finset.sum_ite_mem,ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

private def fullPay (t : ℝ) (v : Values ι) : ℝ≥0∞ :=
  ({v : Values ι | t ≤ positiveTotal v ∧ t ≤ negativeTotal v} : Set _).indicator
    (fun _ => ENNReal.ofReal t) v

private def price4 (F : Marginals ι) (i : ι) := (scalarRevenue (positiveBranch (F i))).toReal / 4
private def guardPay (F : Marginals ι) (t : ℝ) (v : Values ι) :=
  ENNReal.ofReal (menuPayment false (activation (price4 F)) v) + fullPay t v

private lemma get_meas (F : Marginals ι) (t : ℝ) : Measurable (guardPay F t) := by
  have h : HasFree (activation (price4 F)) := by
    classical
    simp [HasFree,activation]
  exact (menu_meas false ⟨_,h.1⟩).ennreal_ofReal.add
    (measurable_const.indicator (by unfold positiveTotal negativeTotal; measurability))

private lemma get_upper (F : Marginals ι) {t : ℝ} (ht : 0 < t) :
    (∫⁻ v,guardPay F t v ∂productLaw F) ≤ 2 * benchmark (productLaw F) := by
  have h : HasFree (activation (price4 F)) := by
    classical
    simp [HasFree,activation]
  have hmeas : MeasurableSet {v : Values ι | t ≤ positiveTotal v ∧ t ≤ negativeTotal v} := by
    unfold positiveTotal negativeTotal; measurability
  unfold guardPay fullPay
  rw [lintegral_add_right _ (measurable_const.indicator hmeas),lintegral_indicator_const hmeas,two_mul]
  exact add_le_add (le_max_of_le_left (le_max_of_le_left (le_iSup_of_le (price4 F)
    (le_iSup_of_le (fun i => div_nonneg ENNReal.toReal_nonneg (by norm_num)) le_rfl))))
    (le_max_of_le_right (le_iSup_of_le t (le_iSup_of_le ht.le le_rfl)))

private def aa (F : Marginals ι) (i : ι) := (scalarRevenue (positiveBranch (F i))).toReal

private lemma slice_good (F : Marginals ι) (S : Finset ι) (hF : BranchScope F)
    (hh : BranchHalfTail F) (hs : signWeight F S ≠ 0) {t : ℝ} (ht : 0 < t)
    (y : Values {i // i ∉ S}) (hy : t ≤ ∑ i,-y i) :
    ENNReal.ofReal (clipA (aa F) t S) ≤
      8 * ∫⁻ x,guardPay F t (joinOrth S x y) ∂Measure.pi (fun i : S => positiveBranch (F i)) := by
  let W : Marginals S := fun i => positiveBranch (F i)
  have hw := (side_controls F hF.1 S hs).1
  have : ∀ i, IsProbabilityMeasure (W i) := hw.1
  have hhalf (i : S) : HalfTail (W i) := by
    apply (hh i).1
    unfold signWeight at hs
    simpa [i.property] using Finset.prod_ne_zero_iff.mp hs i.val (Finset.mem_univ _)
  have hp (i : ι) : 0 ≤ price4 F i := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have ha (i : ι) : 0 ≤ aa F i := ENNReal.toReal_nonneg
  have hfin (i : ι) : scalarRevenue (positiveBranch (F i)) ≠ ∞ :=
    (branch_data _ (data_scope hF i).1 ht).1
  have hem : ENNReal.ofReal (countPositive (aa F) S) = ∑ i : S, scalarRevenue (W i) := by
    rw [countPositive,Finset.sum_subtype S (p:=fun i => i ∈ S) (F:=inferInstanceAs (Fintype S)) (by simp),
      ENNReal.ofReal_sum_of_nonneg (fun i : S => fun _ => ha i.val)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfin _)
  have he (x : Values S) : (∑ i ∈ Finset.univ \ S, joinOrth S x y i) = ∑ i,y i := by
    rw [Finset.sum_subtype _ (p:=fun i => i ∉ S) (by simp)]
    exact Finset.sum_congr rfl fun i _ => by simp [joinOrth,i.property]
  have hyt : (∑ i,y i) ≤ -t := by rw [Finset.sum_neg_distrib] at hy; linarith
  unfold clipA
  rcases le_total (countPositive (aa F) S) (4*t) with h | h
  · rw [min_eq_left h,hem]
    have hprice : ∑ i ∈ S,price4 F i ≤ t := by
      change ∑ i ∈ S,aa F i / 4 ≤ t
      rw [← Finset.sum_div]; unfold countPositive at h; linarith
    let f (i : S) (x : Values S) := post (price4 F i) (x i)
    have hf (i : S) : Measurable (f i) := (post_meas _).comp (measurable_pi_apply _)
    have hdom (x : Values S) : ∑ i, f i x ≤ guardPay F t (joinOrth S x y) := by
      apply le_add_right
      have hc := charged S (price4 F) (joinOrth S x y) hp (by rw [he]; linarith)
      rw [Finset.sum_subtype S (p:=fun i => i ∈ S) (F:=inferInstanceAs (Fintype S)) (by simp)] at hc
      simpa [f,joinOrth] using hc
    refine le_trans ?_ (mul_le_mul_right (lintegral_mono (μ:=Measure.pi W) hdom) 8)
    rw [lintegral_finsetSum _ (f:=f) (fun i _ => hf i),Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have eq : (∫⁻ x, f i x ∂Measure.pi W) = ENNReal.ofReal (price4 F i) * W i (Set.Ici (price4 F i)) :=
      ((measurePreserving_eval W i).lintegral_comp (post_meas _)).trans (lintegral_indicator_const measurableSet_Ici _)
    rw [eq]
    have htail : (1/2 : ℝ≥0∞) ≤ W i (Set.Ici (price4 F i)) := by
      refine (hhalf i).trans (measure_mono_ae ?_)
      have hn : ∀ᵐ z ∂W i, 0 ≤ z := by simpa [ae_iff,Set.Iio] using hw.2 i
      filter_upwards [hn] with z hz hhit
      have hz' : aa F i ≤ z := ENNReal.toReal_le_of_le_ofReal hz hhit
      change aa F i / 4 ≤ z
      linarith
    apply le_trans _ (mul_le_mul_right (mul_le_mul_right htail (ENNReal.ofReal (price4 F i))) 8)
    change scalarRevenue (W i) ≤ 8 * (ENNReal.ofReal ((scalarRevenue (W i)).toReal/4)*(1/2))
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4), ENNReal.ofReal_toReal (show scalarRevenue (W i) ≠ ∞ from hfin _)]
    apply (ENNReal.toReal_le_toReal (hfin i) (by have : scalarRevenue (W i) ≠ ∞ := hfin i; finiteness)).mp
    simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤4),ENNReal.toReal_one]
    norm_num; linarith
  rw [min_eq_right h,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  norm_num only [ENNReal.ofReal_ofNat]
  let A := {x : Values S | t ≤ ∑ i,x i}
  have hm : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hA : (1/2:ℝ≥0∞) ≤ Measure.pi W A := by
    refine (agg W hw hhalf).trans (measure_mono ?_)
    intro x hx
    change _ / 2 ≤ ENNReal.ofReal (∑ i,x i) at hx
    rw [← hem,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] at hx
    change t ≤ ∑ i,x i
    by_contra! hbad
    exact ((ENNReal.ofReal_lt_ofReal_iff (show 0 < countPositive (aa F) S / 2 by linarith)).mpr
      (show (∑ i,x i) < countPositive (aa F) S / 2 by linarith)).not_ge hx
  have hdom (x : Values S) : A.indicator (fun _ => ENNReal.ofReal t) x ≤ guardPay F t (joinOrth S x y) := by
    by_cases hx : x ∈ A
    · apply le_add_left
      rw [Set.indicator_of_mem hx,fullPay]
      refine le_of_eq (Set.indicator_of_mem ?_ (fun _ => ENNReal.ofReal t)).symm
      constructor
      · apply le_trans (b:=∑ i ∈ S, max (joinOrth S x y i) 0) _
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => le_max_right _ _)
        rw [Finset.sum_subtype S (p:=fun i => i ∈ S) (by simp)]
        exact le_trans (show t ≤ ∑ i,x i from hx) (Finset.sum_le_sum fun i _ => by
          simp [joinOrth,i.property])
      · apply le_trans (b:=∑ i ∈ Finset.univ \ S, max (-joinOrth S x y i) 0) _
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _)
        apply le_trans _ (Finset.sum_le_sum fun i _ => le_max_left _ _)
        rw [Finset.sum_neg_distrib,he]; linarith
    rw [Set.indicator_of_notMem hx]; exact bot_le
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono (μ:=Measure.pi W) hdom) 8)
  rw [lintegral_indicator_const hm]
  apply le_trans _ (mul_le_mul_right (mul_le_mul_right hA (ENNReal.ofReal t)) 8)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one];norm_num;linarith

private def lost (F : Marginals ι) (t : ℝ) (S : Finset ι) : ℝ :=
  ∏ i, if i ∈ S then 1 else 1-avg (F i) t/2

private lemma get_partial (F : Marginals ι) (S : Finset ι) (hF : BranchScope F)
    (hh : BranchHalfTail F) (hs : signWeight F S ≠ 0) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (clipA (aa F) t S * (1-2*lost F t S)) ≤
       8 * ∫⁻ v, guardPay F t v ∂orthantLaw F S := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  let X := Measure.pi (fun i : S => positiveBranch (F i))
  let W : Marginals {i // i ∉ S} := fun i => negativeBranch (F i)
  have hn (i : {i // i ∉ S}) := neg_cond (D:=F i) (by
    unfold signWeight at hs
    simpa [i.property] using Finset.prod_ne_zero_iff.mp hs i.val (Finset.mem_univ _))
  have : ∀ i, IsProbabilityMeasure (W i) := fun i => (hn i).1
  have hw : nonnegativeLaws W := ⟨this, fun i => measure_eq_zero_iff_ae_notMem.mpr
    ((hn i).2.mono fun _ h => not_lt.mpr h.le)⟩
  let Y := Measure.pi W
  let B := {y : Values {i // i ∉ S} | t ≤ ∑ i, min (y i) t}
  have hm : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  have hB : 1-2*lost F t S ≤ Y.real B := by
    have h := fail_bound W hw ht (unitCost true t) (unit_mem true ht)
      (fun x hx => by simp [unitCost,max_eq_left hx]) (by unfold unitCost; simp; fun_prop) ∅
    have he : lost F t S = ∏ i : {i // i ∉ S}, (1-avg (F i) t/2) := by
      rw [lost,Finset.prod_ite]
      simp only [Finset.prod_const_one,one_mul]
      exact Finset.prod_subtype _ (p:=fun i => i ∉ S) (by simp) _
    rw [he]
    simpa [B,Y,W,avg,productLaw] using h
  have : ∀ i, IsProbabilityMeasure (part F S i) := part_probability F hF.1 S hs
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)
  have hG : (fun i : S => part F S i) = (fun i : S => positiveBranch (F i)) := by
    funext i; simp [part,sideSet,positiveBranch,i.property]
  have hN : (fun i : {i // i ∉ S} => part F S i) = reflectedMarginals W := by
    funext i
    simp only [part,sideSet,if_neg i.property,reflectedMarginals,W,negativeBranch]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp
  have mp : MeasurePreserving e.symm (X.prod (Measure.map (fun y => -y) Y)) (orthantLaw F S) := by
    have mp' := (measurePreserving_piEquivPiSubtypeProd (part F S) (fun i => i ∈ S)).symm e
    rw [hG,hN] at mp'
    rw [law_eq]
    have hmap : Measure.map (fun y => -y) Y = productLaw (reflectedMarginals W) := (reflect_law W hw.1).symm
    rw [hmap]; unfold productLaw
    convert mp' using 1
    unfold X
    congr 2 <;> exact Subsingleton.elim _ _
  have : ∀ i : S, IsProbabilityMeasure (positiveBranch (F i)) := (side_controls F hF.1 S hs).1.1
  have hpa : 0 ≤ clipA (aa F) t S := le_min (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (by positivity)
  rw [← mp.lintegral_comp_emb e.symm.measurableEmbedding, lintegral_prod_symm (fun z => guardPay F t (e.symm z))
    ((get_meas F t).comp e.symm.measurable).aemeasurable, measurableEmbedding_neg.lintegral_map,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply le_trans (b := ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal (clipA (aa F) t S)) y ∂Y)
  · rw [lintegral_indicator_const hm, ENNReal.ofReal_mul hpa]
    exact mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal hB) _
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy]
    apply slice_good F S hF hh hs ht (-y)
    simp only [Pi.neg_apply,neg_neg]
    exact le_trans (show t ≤ ∑ i,min (y i) t from hy) (Finset.sum_le_sum fun _ _ => min_le_left _ _)
  rw [Set.indicator_of_notMem hy]; exact bot_le

private lemma neg_real (F : Marginals ι) (hF : BranchScope F) (i : ι) :
    negativeProbability (F i) = 1 - signP F i := by
  have := hF.1 i
  have h := measureReal_compl (μ := F i) (measurableSet_Ioi (a := (0:ℝ)))
  rw [Set.compl_Ioi, show Set.Iic (0:ℝ) = Set.Iio 0 ∪ {0} by ext; simp [le_iff_lt_or_eq],
    measureReal_union (by simp [Set.disjoint_left]; intro a h; exact h.ne) (measurableSet_singleton _)] at h
  simpa [negativeProbability,measureReal_def,hF.2.1 i,signP] using h

private lemma weighted_extract (F : Marginals ι) (hF : BranchScope F) (hh : BranchHalfTail F)
    {t : ℝ} (ht : 0 < t) (hs : ∑ i, (1-signP F i)*avg (F i) t = 4) :
    ENNReal.ofReal (cubeExpectation (signP F) (clipA (aa F) t)) ≤ 35 * benchmark (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  let p := signP F
  let g := clipA (aa F) t
  have hp := signP_mem hF.1
  have hg (S : Finset ι) : 0 ≤ g S := le_min (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
  have hc := clip_data (aa F) (fun _ => ENNReal.toReal_nonneg) t
  let z (S : Finset ι) := g S * (1-2*lost F t S)
  have tilt : (∑ S, wt p S * g S * lost F t S) ≤ Real.exp (-2) * (2*cubeExpectation p g) :=
    tilt_bound p (fun i => avg (F i) t) hp (fun i => (avg_data (F i) ht).1) hs g hg hc.1 hc.2
  have hreal : cubeExpectation p g * 16 ≤ 35 * ∑ S,wt p S * z S := by
    have hE : Real.exp (-2) ≤ 19/140 := by
      rw [show (-2:ℝ)=-(1+1) by norm_num,Real.exp_neg,Real.exp_add,← one_div,div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_one_gt_d9]
    have h0 : 0 ≤ cubeExpectation p g := by
      rw [cube_eq]; exact Finset.sum_nonneg fun _ _ =>
        mul_nonneg (wt_nonneg hp _) (hg _)
    have hid : (∑ S,wt p S * z S) = cubeExpectation p g - 2 * (∑ S,wt p S * g S * lost F t S) := by
      rw [cube_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by unfold z; ring
    rw [hid]
    linarith [tilt.trans (mul_le_mul_of_nonneg_right hE (show 0 ≤ 2*cubeExpectation p g by positivity))]
  have hbound : ENNReal.ofReal (∑ S,wt p S*z S) ≤ 16*benchmark (productLaw F) := by
    have hle : ENNReal.ofReal (∑ S,wt p S*z S) ≤ ∑ S, signWeight F S * ENNReal.ofReal (z S) := by
      simp_rw [sign_real hF]
      classical
      generalize (Finset.univ : Finset (Finset ι)) = U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert S U hu ih =>
        rw [Finset.sum_insert hu,Finset.sum_insert hu]
        exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_mul (wt_nonneg hp S)).le ih)
    refine hle.trans ?_
    calc
      _ ≤ ∑ S : Finset ι, 8 * ∫⁻ v in Set.univ.pi (sideSet S), guardPay F t v ∂Measure.pi F := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases h : signWeight F S = 0
        · rw [h, zero_mul]; exact bot_le
        have he := restricted_law F hF.1 S h
        rw [orthant_eq,productLaw] at he
        rw [he,lintegral_smul_measure,smul_eq_mul,mul_left_comm]
        exact mul_le_mul_right (get_partial F S hF hh h ht) _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine (mul_le_mul_right ((sign_sum_le F _).trans (get_upper F ht)) 8).trans ?_
        rw [← mul_assoc]; norm_num
  rw [← ENNReal.mul_le_mul_iff_left (show (16:ℝ≥0∞) ≠ 0 by norm_num) (by finiteness)]
  apply le_trans (b:=ENNReal.ofReal (35 * ∑ S,wt p S*z S))
  · rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul' (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 35), ENNReal.ofReal_ofNat]
  exact (mul_le_mul_right hbound 35).trans (le_of_eq (by ac_rfl))

private lemma neg_core {Q : ℕ} (F : Marginals (Fin Q))
    (hF : BranchScope F) (hhalf : BranchHalfTail F) (hLambda : 4 < lambda F) :
    ∃ t : ℝ, 0 < t ∧ negativeCappedMean F t = ENNReal.ofReal (4 * t) ∧
      signExpectation F (phiMinus F t) ≤ 35 * benchmark (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  obtain ⟨t,ht,h⟩ := threshold F hF.1 hLambda
  refine ⟨t,ht,?_,?_⟩
  · have he (i : Fin Q) : F i (Set.Iio 0) * cappedMean (negativeBranch (F i)) t =
        ENNReal.ofReal (t * (negativeProbability (F i)*avg (F i) t)) := by
      rw [(avg_data (F i) ht).2.1,show t * (negativeProbability (F i)*avg (F i) t) =
        negativeProbability (F i)*(t*avg (F i) t) by ring,
        ENNReal.ofReal_mul (show 0 ≤ negativeProbability (F i) from ENNReal.toReal_nonneg),
        negativeProbability,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    unfold negativeCappedMean
    simp_rw [he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le
      (mul_nonneg (show 0 ≤ negativeProbability (F i) from ENNReal.toReal_nonneg) (avg_data (F i) ht).1.1)),
      ← Finset.mul_sum,h,mul_comm]
  simp_rw [neg_real F hF] at h
  let q (i : Fin Q) := t * avg (F i) t
  let f (S : Finset (Fin Q)) := min (countPositive (aa F) S) (countNegative q S)
  have hn (S : Finset (Fin Q)) : 0 ≤ f S := le_min (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
    (Finset.sum_nonneg (fun i _ => mul_nonneg ht.le (avg_data (F i) ht).1.1))
  have he (S : Finset (Fin Q)) : phiMinus F t S ≤ ENNReal.ofReal (f S) := by
    unfold f
    rw [phiMinus, ENNReal.ofReal_min]
    apply min_le_min
    · exact (lift_sum (fun i => scalarRevenue (positiveBranch (F i)))
        (fun i => (branch_data _ (data_scope hF i).1 ht).1) S).le
    rw [countNegative,ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ q i from
      mul_nonneg ht.le (avg_data (F i) ht).1.1)]
    exact Finset.sum_le_sum fun i _ => (avg_data (F i) ht).2.2.1
  apply le_trans (b:=signExpectation F (fun S => ENNReal.ofReal (f S)))
  · exact Finset.sum_le_sum fun S _ => mul_le_mul_right (he S) _
  rw [sign_lift hF _ f hn (fun _ => rfl)]
  exact (ENNReal.ofReal_le_ofReal (compare_min (signP F) (aa F) (fun i => avg (F i) t)
    (signP_mem hF.1) (fun _ => ENNReal.toReal_nonneg) (fun i => (avg_data (F i) ht).1.1) ht h)).trans
    (weighted_extract F hF hhalf ht h)


end

section
variable {ι : Type} [Fintype ι]

private lemma binary_neg (v x : Values ι) : binaryValue (-v) x = binaryValue v x - ∑ i, v i := by
  have he := dot_rev v x
  have he' := dot_rev v (1-x)
  rw [sub_sub_cancel] at he'
  rw [binaryValue, binaryValue, ← max_sub_sub_right, ← max_sub_sub_right, ← max_sub_sub_right]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, sub_self, zero_sub]
  rw [max_comm (dot v x - ∑ i, v i), max_comm 0, show dot v (1-x) - ∑ i,v i = dot (-v) x by linarith,
    show dot v x - ∑ i, v i = dot (-v) (1-x) by linarith]

private lemma binary_payment_neg {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    menuPayment true M (-v) = menuPayment true M v := by
  obtain ⟨x,hx,_,px,hmax⟩ := winner true hm v
  have h (e : Values ι × ℝ) (he : e ∈ M) : prefers true (-v) e x := by
    have hy := hmax _ he
    simp only [prefers, payoff, ↓reduceIte] at hy ⊢
    rw [binary_neg, binary_neg]
    exact ⟨by linarith [hy.1], fun eq => hy.2 (by linarith)⟩
  exact (best_spec hx h).2.trans px

private lemma mech_inv (m : DirectMechanism ι) : reflectMechanism (reflectMechanism m) = m := by
  cases m; simp [reflectMechanism]

private lemma rev_opt (F : Measure (Values ι)) :
    optRel (Measure.map (fun x => -x) F) = optRel F := by
  have ht {m : DirectMechanism ι} (h : RelaxedOn Set.univ m) :
      RelaxedOn Set.univ (reflectMechanism m) := reflect_ok h
  have he {m : DirectMechanism ι} (h : RelaxedOn Set.univ m) :
      revenue (Measure.map (fun x => -x) F) m = revenue F (reflectMechanism m) := by
    have hp : Measurable m.price := h.1.2.1.comp (measurable_id.subtype_mk (h := fun _ => Set.mem_univ _))
    rw [revenue, lintegral_map hp.ennreal_ofReal (by fun_prop)]
    rfl
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun hm => ?_
    rw [he hm]
    exact le_iSup_of_le _ (le_iSup_of_le (ht hm) le_rfl)
  · refine iSup_le fun m => iSup_le fun hm => ?_
    refine le_iSup_of_le _ (le_iSup_of_le (ht hm) ?_)
    rw [he (ht hm), mech_inv]

private lemma reflect_est {Q : ℕ} (T : Set (Values (Fin Q)))
    (m : DirectMechanism (Fin Q)) (F : Marginals (Fin Q)) (hF : ProbabilityMarginals F) :
    (RelaxedOn T m ↔ RelaxedOn (reflectDomain T) (reflectMechanism m)) ∧
    reflectMechanism (reflectMechanism m) = m ∧
    (∀ v, (reflectMechanism m).price (-v) = m.price v) ∧
    optRel (productLaw (reflectedMarginals F)) = optRel (productLaw F) ∧
    sRevPlus (productLaw (reflectedMarginals F)) = sRevMinus (productLaw F) ∧
    sRevMinus (productLaw (reflectedMarginals F)) = sRevPlus (productLaw F) ∧
    fullRev (productLaw (reflectedMarginals F)) = fullRev (productLaw F) ∧
    benchmark (productLaw (reflectedMarginals F)) = benchmark (productLaw F) ∧
    benchmarkSym (productLaw (reflectedMarginals F)) = benchmarkSym (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have ht : reflectDomain (reflectDomain T) = T := by ext; simp [reflectDomain]
  have hm : RelaxedOn T m ↔ RelaxedOn (reflectDomain T) (reflectMechanism m) := by
    refine ⟨reflect_ok, fun h => ?_⟩
    simpa only [ht, mech_inv] using reflect_ok h
  have map : productLaw (reflectedMarginals F) = Measure.map (fun v => -v) (productLaw F) := by
    exact (Measure.pi_map_pi (μ := F) (f := fun _ (x:ℝ) => -x) (fun i => by fun_prop)).symm
  have hp : sRevPlus (productLaw (reflectedMarginals F)) = sRevMinus (productLaw F) := by
    rw [map, sRevPlus, sRevMinus]
    refine iSup_congr fun p => iSup_congr fun h => ?_
    rw [menuRevenue, lintegral_map (menu_meas false ⟨_, (valid_activation h).1.1⟩).ennreal_ofReal (by fun_prop)]
    simp_rw [deact_payment]; rfl
  have hn : sRevMinus (productLaw (reflectedMarginals F)) = sRevPlus (productLaw F) := by
    rw [map, sRevPlus, sRevMinus]
    refine iSup_congr fun p => iSup_congr fun h => ?_
    rw [menuRevenue, lintegral_map (menu_meas false ⟨_, (deact_free p).1⟩).ennreal_ofReal (by fun_prop)]
    simp_rw [← deact_payment, neg_neg]; rfl
  have hf : fullRev (productLaw (reflectedMarginals F)) = fullRev (productLaw F) := by
    rw [map, fullRev, fullRev]
    refine iSup_congr fun p => iSup_congr fun _ => ?_
    rw [Measure.map_apply (by fun_prop) (by unfold positiveTotal negativeTotal; measurability)]
    congr 2
    ext v; simp [positiveTotal, negativeTotal, and_comm]
  have hs : sRevSym (productLaw (reflectedMarginals F)) = sRevSym (productLaw F) := by
    rw [map, sRevSym, sRevSym]
    refine iSup_congr fun p => iSup_congr fun _ => ?_
    have h : (symmetrize (activation p)).Nonempty := by
      classical
      simp [symmetrize, activation]
    rw [menuRevenue, lintegral_map (menu_meas true h).ennreal_ofReal (by fun_prop)]
    simp_rw [binary_payment_neg h]; rfl
  exact ⟨hm, mech_inv m, fun v => by simp [reflectMechanism], by rw [map, rev_opt], hp, hn, hf,
    by rw [benchmark, benchmark, sRevBoth, sRevBoth, hp, hn, hf, max_comm (sRevMinus _)],
    by rw [benchmarkSym, benchmarkSym, hs, hf]⟩


end

section
variable {ι : Type} [Fintype ι]

private lemma menu_implementation {M : Menu ι} (hm : ValidMenu M) : ImplementsMenu M := by
  obtain ⟨d, hd, h⟩ := select_best true M ⟨_, hm.1.1⟩
  refine ⟨⟨fun v => (d v).1, fun v => (d v).2⟩, ⟨⟨hd.fst.comp measurable_subtype_coe,
    hd.snd.comp measurable_subtype_coe, fun v _ => hm.2 _ (h v).1⟩, ?_, ?_⟩, ?_⟩
  · intro v _
    apply le_trans _ ((h v).2 _ hm.1.1).1
    change outside v ≤ binaryValue v 0 - 0
    rw [sub_zero, outside, max_comm]
    exact le_max_right _ _
  · intro v _ w _
    exact ((h v).2 _ (h w).1).1
  · intro v
    obtain ⟨hv, hp⟩ := best_spec (h v).1 (h v).2
    exact ⟨(h v).1, hv.symm, hp.symm⟩

private def pairEntry (x y : Values ι × ℝ) : Values ι × ℝ :=
  ((fun i => (x.1 i + 1 - y.1 i) / 2), (x.2 + y.2)/2)

private lemma pair_mem {M : Menu ι} {x y : Values ι × ℝ} (hx : x ∈ M) (hy : y ∈ M) :
    pairEntry x y ∈ symmetrize M :=
  Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩

private lemma split_pair {M : Menu ι} {e : Values ι × ℝ} (he : e ∈ symmetrize M) :
    ∃ x ∈ M, ∃ y ∈ M, pairEntry x y = e := by
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
  exact ⟨x,(Finset.mem_product.mp hxy).1,y,(Finset.mem_product.mp hxy).2,rfl⟩

private lemma sym_valid {M : Menu ι} (h : ValidMenu M) : ValidMenu (symmetrize M) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have he : pairEntry (0, (0:ℝ)) (1, 0) = ((0 : Values ι),0) := by
      ext <;> simp [pairEntry]
    rw [← he]; exact pair_mem h.1.1 h.1.2
  · have he : pairEntry (1, (0:ℝ)) (0, 0) = ((1 : Values ι),0) := by
      ext <;> norm_num [pairEntry]
    rw [← he]; exact pair_mem h.1.2 h.1.1
  · intro e he
    obtain ⟨x,hx,y,hy,rfl⟩ := split_pair he
    exact ⟨div_nonneg (add_nonneg (h.2 x hx).1 (h.2 y hy).1) (by norm_num), fun i => by
      obtain ⟨h1,h2⟩ := (h.2 x hx).2 i
      obtain ⟨h3,h4⟩ := (h.2 y hy).2 i
      simp only [pairEntry, Set.mem_Icc]
      constructor <;> linarith⟩

private lemma sym_reverse (M : Menu ι) : ReverseClosed (symmetrize M) := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := split_pair he
  have heq : (1 - (pairEntry x y).1, (pairEntry x y).2) = pairEntry y x := by
    ext <;> simp [pairEntry] <;> ring
  rw [heq]; exact pair_mem hy hx

private lemma pair_util (v : Values ι) (x y : Values ι × ℝ) :
    payoff false v (pairEntry x y) = ((∑ i, v i) + payoff false v x + payoff false (-v) y) / 2 := by
  have he : (∑ i, v i * ((x.1 i + 1 - y.1 i)/2)) =
      ((∑ i, v i) + (∑ i, v i * x.1 i) + (∑ i, -v i * y.1 i)) / 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [payoff, Bool.false_eq_true, ↓reduceIte, pairEntry, dot, Pi.neg_apply, he]
  ring

private lemma true_upper {M : Menu ι} (hm : ValidMenu M) (hr : ReverseClosed M)
    (v : Values ι) (e : Values ι × ℝ) (he : e ∈ M) : payoff true v e ≤ menuValue false M v := by
  obtain ⟨d, _, hd, _, hmax⟩ := winner false ⟨_, hm.1.1⟩ v
  have hu (x : Values ι × ℝ) (hx : x ∈ M) : dot v x.1 - x.2 ≤ menuValue false M v :=
    ((hmax x hx).1).trans hd.le
  have h0 := hu _ hm.1.1
  have h1 := hu _ hm.1.2
  simp [dot] at h0 h1
  change binaryValue v e.1 - e.2 ≤ _
  rw [sub_le_iff_le_add]
  exact max_le (max_le (sub_le_iff_le_add.mp (hu _ he)) (sub_le_iff_le_add.mp (hu _ (hr e he))))
    ((max_le h1 h0).trans (le_add_of_nonneg_right (hm.2 e he).1))

private lemma sym_payments {M : Menu ι} (h : ValidMenu M) (v : Values ι) :
    menuValue false (symmetrize M) v =
      ((∑ i, v i) + menuValue false M v + menuValue false M (-v)) / 2 ∧
    menuPayment false M v / 2 ≤ menuPayment false (symmetrize M) v ∧
    menuPayment false M v / 2 ≤ menuPayment true (symmetrize M) v := by
  obtain ⟨x,hx,ux,px,bx⟩ := winner false ⟨_, h.1.1⟩ v
  obtain ⟨y,hy,uy,_,by'⟩ := winner false ⟨_, h.1.1⟩ (-v)
  have hv := sym_valid h
  obtain ⟨z,hz,uz,pz,bz⟩ := winner false ⟨_, hv.1.1⟩ v
  have hu : menuValue false (symmetrize M) v = payoff false v (pairEntry x y) := by
    refine le_antisymm (uz.ge.trans ?_) (((bz _ (pair_mem hx hy)).1).trans uz.le)
    obtain ⟨a,ha,b,hb,rfl⟩ := split_pair hz
    rw [pair_util, pair_util]
    linarith [(bx _ ha).1, (by' _ hb).1]
  have hp : menuPayment false M v / 2 ≤ menuPayment false (symmetrize M) v := by
    rw [← pz, ← px]
    refine le_trans ?_ ((bz _ (pair_mem hx hy)).2 (hu.symm.trans uz.symm))
    simp only [pairEntry]; linarith [(h.2 y hy).1]
  refine ⟨by rw [hu, pair_util, ux, uy], hp, hp.trans ?_⟩
  obtain ⟨w,hw,_,pw,bw⟩ := winner true ⟨_, hv.1.1⟩ v
  rw [← pz, ← pw]
  apply (bw _ hz).2
  refine le_antisymm (bw _ hz).1 ((true_upper hv (sym_reverse M) v w hw).trans (uz.ge.trans ?_))
  change dot v z.1 - z.2 ≤ binaryValue v z.1 - z.2
  exact sub_le_sub_right (le_max_of_le_left (le_max_left _ _)) _

private lemma sym_lower {Q : ℕ} (M : Menu (Fin Q)) (hM : ValidMenu M)
    (F : Measure (Values (Fin Q))) [IsProbabilityMeasure F] :
    ValidMenu (symmetrize M) ∧ ReverseClosed (symmetrize M) ∧ ImplementsMenu (symmetrize M) ∧
    (∀ v, menuValue false (symmetrize M) v =
      ((∑ i, v i) + menuValue false M v + menuValue false M (-v)) / 2 ∧
      menuPayment false M v / 2 ≤ menuPayment false (symmetrize M) v) ∧
    (1 / 2 : ℝ≥0∞) * menuRevenue false F M ≤ menuRevenue true F (symmetrize M) := by
  exact ⟨sym_valid hM, sym_reverse M, menu_implementation (sym_valid hM),
    fun v => ⟨(sym_payments hM v).1, (sym_payments hM v).2.1⟩, by
      rw [menuRevenue, menuRevenue, ← lintegral_const_mul' _ _ (by finiteness)]
      apply lintegral_mono
      intro v
      have h := ENNReal.ofReal_le_ofReal (sym_payments hM v).2.2
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] at h
      norm_num [div_eq_mul_inv, mul_comm] at h ⊢
      exact h⟩


end

private lemma info_le {ι : Type} [Fintype ι] (F : Measure (Values ι)) : opt F ≤ optRel F := by
  classical
  refine iSup_le fun m => iSup_le fun hm => ?_
  have ha : Measurable m.allocation := hm.1.1.comp
    (measurable_id.subtype_mk (h := fun _ => Set.mem_univ _))
  let X (v : Values ι) := if dot v (1-m.allocation v) ≤ dot v (m.allocation v)
      then m.allocation v else 1-m.allocation v
  let Y (v : Values ι) : Values ι := if 0 ≤ ∑ i,v i then 1 else 0
  let A (v : Values ι) := if dot v (Y v) ≤ dot v (X v) then X v else Y v
  have hx : Measurable X := by
    unfold X dot
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ha (measurable_const.sub ha)
  have hy : Measurable Y := by
    unfold Y
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const
  have hmA : Measurable A := by
    unfold A dot
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) hx hy
  have he (v : Values ι) : dot v (A v) = binaryValue v (m.allocation v) := by
    have heX : dot v (X v) = max (dot v (m.allocation v)) (dot v (1-m.allocation v)) := by
      unfold X; split_ifs with h
      · exact (max_eq_left h).symm
      exact (max_eq_right (le_of_not_ge h)).symm
    have heY : dot v (Y v) = max (∑ i,v i) 0 := by
      unfold Y; split_ifs with h
      · rw [max_eq_left h]; simp [dot]
      rw [max_eq_right (le_of_not_ge h)]; simp [dot]
    rw [binaryValue,← heX,← heY]
    unfold A; split_ifs with h
    · exact (max_eq_left h).symm
    exact (max_eq_right (le_of_not_ge h)).symm
  have hle (v w : Values ι) : dot v (A w) ≤ binaryValue v (m.allocation w) := by
    unfold A X Y binaryValue
    split_ifs <;> simp [dot] <;> grind
  let d : DirectMechanism ι := ⟨A,m.price⟩
  have hd : RelaxedOn Set.univ d := by
    refine ⟨⟨hmA.comp measurable_subtype_coe,hm.1.2.1,?_⟩,?_,?_⟩
    · intro v hv
      refine ⟨(hm.1.2.2 v hv).1,fun i => ?_⟩
      have hk := (hm.1.2.2 v hv).2 i
      change A v i ∈ _
      unfold A X Y
      split_ifs <;> simp [Set.mem_Icc] at hk ⊢ <;> constructor <;> linarith [hk.1,hk.2]
    · intro v hv w hw
      change dot v (A w) - m.price w ≤ dot v (A v) - m.price v
      rw [he]
      exact (sub_le_sub_right (hle v w) _).trans (hm.2.2 v hv w hw)
    · intro v hv
      change _ ≤ dot v (A v) - m.price v
      rw [he]; exact hm.2.1 v hv
  exact le_iSup_of_le d (le_iSup_of_le hd le_rfl)

private lemma negative_positive (D : Measure ℝ) [IsProbabilityMeasure D] (h : D (Set.Iio 0) ≠ 0) :
    0 < branchRevenue D false := by
  obtain ⟨hp,he⟩ := neg_cond h
  by_contra! hle
  have hzero : scalarRevenue (negativeBranch D) = 0 := le_antisymm hle bot_le
  have hnil (n : ℕ) : negativeBranch D (Set.Ici (1/((n:ℝ)+1))) = 0 := by
    have ht : 0 < 1 / ((n:ℝ)+1) := by positivity
    have hu : ENNReal.ofReal (1 / ((n:ℝ)+1)) * negativeBranch D (Set.Ici (1/((n:ℝ)+1))) ≤
        scalarRevenue (negativeBranch D) := le_iSup_of_le _ (le_iSup_of_le ht.le le_rfl)
    rw [hzero] at hu
    exact (mul_eq_zero.mp (le_antisymm hu bot_le)).resolve_left (ENNReal.ofReal_pos.mpr ht).ne'
  have hae := measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hnil)
  obtain ⟨x,hx,hn⟩ := (he.and hae).exists
  obtain ⟨n,h⟩ := exists_nat_one_div_lt hx
  exact hn (Set.mem_iUnion.mpr ⟨n,h.le⟩)

private lemma tail_average {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F) (t : ℝ) (ht : 0 < t) :
    signExpectation F (tailsMinus F t) ≤ ENNReal.ofReal (∑ i, negativeProbability (F i) * avg (F i) t) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  let w (i : Fin Q) := avg (F i) t
  have hw (i : Fin Q) : 0 ≤ w i := (avg_data (F i) ht).1.1
  have hn (S : Finset (Fin Q)) : 0 ≤ countNegative w S := Finset.sum_nonneg fun _ _ => hw _
  have hu (S : Finset (Fin Q)) : tailsMinus F t S ≤ ENNReal.ofReal (countNegative w S) := by
    rw [countNegative,ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
    exact Finset.sum_le_sum fun i _ => (avg_data (F i) ht).2.2.2
  refine le_trans (b := signExpectation F (fun S => ENNReal.ofReal (countNegative w S)))
    (Finset.sum_le_sum fun S _ => mul_le_mul_right (hu S) _) ?_
  rw [sign_lift hF _ _ hn (fun _ => rfl),← complement_cube]
  have he : (fun S => countNegative w Sᶜ) = countPositive w := by
    funext S; simp only [countNegative,← Finset.compl_eq_univ_sdiff,compl_compl,countPositive]
  rw [he,positive_mean]
  exact le_of_eq (congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => by
    rw [neg_real F hF i,mul_comm]))

private lemma negative_budget {Q : ℕ} (hQ : 0 < Q) (F : Marginals (Fin Q)) (hF : BranchScope F)
    (hh : BranchHalfTail F) : ∃ t : ℝ, 0 < t ∧ signExpectation F (phiMinus F t) ≤
      35 * benchmark (productLaw F) ∧ signExpectation F (tailsMinus F t) ≤ ENNReal.ofReal 4 := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  rcases lt_or_ge 4 (lambda F) with h | h
  · obtain ⟨t,ht,he,hneg⟩ := neg_core F hF hh h
    refine ⟨t,ht,hneg, (tail_average F hF t ht).trans ?_⟩
    let A := ∑ i, negativeProbability (F i) * avg (F i) t
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (avg_data (F i) ht).1.1
    have eq : negativeCappedMean F t = ENNReal.ofReal (t*A) := by
      unfold A negativeCappedMean
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le
        (mul_nonneg (show 0 ≤ negativeProbability (F i) from ENNReal.toReal_nonneg) (avg_data (F i) ht).1.1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(avg_data (F i) ht).2.1,mul_left_comm t, ENNReal.ofReal_mul
        (show 0 ≤ negativeProbability (F i) from ENNReal.toReal_nonneg),negativeProbability,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have heq := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg ht.le hA) (by positivity)).mp (eq.symm.trans he)
    exact ENNReal.ofReal_le_ofReal (show A ≤ 4 by apply le_of_mul_le_mul_left _ ht; linarith)
  have : Nonempty (Fin Q) := ⟨⟨0,hQ⟩⟩
  let u (i : Fin Q) := if 0 < branchRevenue (F i) false then (branchRevenue (F i) false).toReal else 1
  have hu (i : Fin Q) : 0 < u i := by
    unfold u
    split_ifs with hi
    · exact ENNReal.toReal_pos hi.ne' (branch_data _ (data_scope hF i).2 (show (0:ℝ)<1 from zero_lt_one)).1
    exact zero_lt_one
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image u Finset.univ_nonempty
  let t := u j
  have ht : 0 < t := hu j
  have hcore (i : Fin Q) : coreMean (negativeBranch (F i)) t ≤ branchRevenue (F i) false := by
    by_cases hi : F i (Set.Iio 0) = 0
    · simp [negativeBranch,conditionalLaw,Measure.restrict_eq_zero.mpr hi,coreMean]
    have hp := negative_positive (F i) hi
    have h1 := hj i (Finset.mem_univ _)
    have h2 : t ≤ (branchRevenue (F i) false).toReal := by
      change t ≤ u i at h1
      simpa only [u,if_pos hp] using h1
    exact (avg_data (F i) ht).2.2.1.trans (ENNReal.ofReal_le_of_le_toReal
      ((mul_le_of_le_one_right ht.le (avg_data (F i) ht).1.2).trans h2))
  refine ⟨t,ht,?_, (tail_average F hF t ht).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ h))⟩
  · apply le_trans (b:=signExpectation F (phi F))
    · exact Finset.sum_le_sum fun S _ => mul_le_mul_right (min_le_min le_rfl
        (Finset.sum_le_sum fun i _ => hcore i)) _
    exact (cond_small F hF hh).trans (mul_le_mul_left (by norm_num) _)
  unfold lambda
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : F i (Set.Iio 0) = 0
  · simp [negativeProbability,hi]
  rw [if_pos (negative_positive (F i) hi)]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (avg_data (F i) ht).1.2

private lemma half_branch {Q : ℕ} (F : Marginals (Fin Q)) (hF : HalfTailScope F) :
    BranchScope F ∧ BranchHalfTail F := by
  refine ⟨⟨hF.1,?_,fun i => ⟨fun hp => ((hF.2.2 i).1 hp).1,fun hn => ((hF.2.2 i).2 hn).1⟩⟩,
    fun i => ⟨fun hp => ((hF.2.2 i).1 hp).2,fun hn => ((hF.2.2 i).2 hn).2⟩⟩
  intro i
  obtain ⟨f,_,_,he,_⟩ := hF.2.1 i
  rw [he]; exact measure_singleton 0

private lemma flip_branch {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F) (hh : BranchHalfTail F) :
    BranchScope (reflectedMarginals F) ∧ BranchHalfTail (reflectedMarginals F) := by
  have hn (D : Measure ℝ) : negativeBranch (Measure.map (fun x : ℝ => -x) D) = positiveBranch D := by
    rw [← neg_pos_branch,Measure.map_map (by fun_prop) (by fun_prop)]
    simp
  have hpos (i : Fin Q) : reflectedMarginals F i (Set.Ioi 0) = F i (Set.Iio 0) := by
    rw [reflectedMarginals,Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1;ext;simp
  have hneg (i : Fin Q) : reflectedMarginals F i (Set.Iio 0) = F i (Set.Ioi 0) := by
    rw [reflectedMarginals,Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1;ext;simp
  refine ⟨⟨reflect_prob F hF.1,?_,?_⟩,?_⟩
  · intro i
    rw [reflectedMarginals,Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      show (fun x : ℝ => -x) ⁻¹' ({0}:Set ℝ) = {0} by ext; simp]
    exact hF.2.1 i
  · intro i
    rw [hpos,hneg,reflectedMarginals,neg_pos_branch,hn]
    exact ⟨(hF.2.2 i).2,(hF.2.2 i).1⟩
  · intro i
    rw [hpos,hneg,reflectedMarginals,neg_pos_branch,hn]
    exact ⟨(hh i).2,(hh i).1⟩

private lemma sym_inequality {Q : ℕ} (F : Marginals (Fin Q)) (hF : ProbabilityMarginals F) :
    benchmark (productLaw F) ≤ 2 * benchmarkSym (productLaw F) := by
  have hh (D : Measure (Values (Fin Q))) [IsProbabilityMeasure D] :
      sRevPlus D ≤ 2 * benchmarkSym D := by
    refine iSup_le fun p => iSup_le fun hp => ?_
    have h := (sym_lower _ (valid_activation hp) D).2.2.2.2
    have h1 : menuRevenue false D (activation p) / 2 ≤ benchmarkSym D := by
      rw [div_eq_mul_inv,mul_comm,← one_div]
      exact h.trans (le_max_of_le_left (le_iSup_of_le p (le_iSup_of_le hp le_rfl)))
    rw [mul_comm]
    exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp h1
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have : IsProbabilityMeasure (productLaw F) := by unfold productLaw; infer_instance
  have : ∀ i, IsProbabilityMeasure (reflectedMarginals F i) := reflect_prob F hF
  have : IsProbabilityMeasure (productLaw (reflectedMarginals F)) := by unfold productLaw; infer_instance
  obtain ⟨_,_,_,_,ha,_,_,_,hb⟩ := reflect_est Set.univ ⟨fun _ => 0,fun _ => 0⟩ F hF
  have hneg := hh (productLaw (reflectedMarginals F))
  rw [ha,hb] at hneg
  refine max_le (max_le (hh _) hneg) ?_
  rw [two_mul]
  exact le_add_right (le_max_right _ _)

private lemma relaxed_eps {Q : ℕ} (hQ : 0 < Q) (F : Marginals (Fin Q)) (hF : BranchScope F)
    (hh : BranchHalfTail F) (ε : ℝ) (hε : 0 < ε) :
    optRel (productLaw F) ≤ 547 * (benchmark (productLaw F) + ENNReal.ofReal ε) := by
  obtain ⟨Θ,hΘ,hval,_,flip,hsmall,hu,ha⟩ := choose_cap F hF ε hε
  let G := if flip then reflectedMarginals F else F
  have hG : BranchScope G ∧ BranchHalfTail G := by
    unfold G; split; exact flip_branch F hF hh; exact ⟨hF,hh⟩
  obtain ⟨t,ht,hm,hb⟩ := negative_budget hQ G hG.1 hG.2
  have eq : optRel (productLaw G) = optRel (productLaw F) ∧
      benchmark (productLaw G) = benchmark (productLaw F) := by
    unfold G; split
    · obtain ⟨_,_,_,ho,_,_,_,he,_⟩ := reflect_est Set.univ ⟨fun _ => 0,fun _ => 0⟩ F hF.1
      exact ⟨ho,he⟩
    exact ⟨rfl,rfl⟩
  have hu' : signExpectation G (uPlus G Θ) ≤ ENNReal.ofReal (5/3*Θ) := by
    rw [show (5:ℝ)/3*Θ = 5*Θ/3 by ring]; exact hu
  have ha' : signExpectation G (tailsPlus G Θ) ≤ ENNReal.ofReal (5/3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    exact ha
  have h := abstract_est G hG.1 Θ t (5/3) 4 hΘ ht hu' ha' (cond_small G hG.1 hG.2) hm hb
    (by norm_num) (by norm_num)
  rw [eq.1,eq.2,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/3),hval] at h
  let a := (5:ℝ)/3*40
  let b := ((5:ℝ)/3+2)*(35+16*(4+2))
  have he : ENNReal.ofReal a + ENNReal.ofReal b = 547 := by
    rw [← ENNReal.ofReal_add (by unfold a; norm_num) (by unfold b; norm_num),
      show a+b = 547 by unfold a b; norm_num,ENNReal.ofReal_ofNat]
  rw [← he,add_mul,show ENNReal.ofReal a = ENNReal.ofReal (5/3)*40 by
    unfold a; rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat],mul_assoc]
  exact h.trans (add_le_add le_rfl (mul_le_mul_right (le_add_right le_rfl) _))

private lemma half_result {Q : ℕ} (hQ : 0 < Q) (F : Marginals (Fin Q))
    (hF : HalfTailScope F) :
    opt (productLaw F) ≤ 1094 * benchmarkSym (productLaw F) := by
  obtain ⟨hf,hh⟩ := half_branch F hF
  let R := benchmark (productLaw F)
  have hc : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have hlim := ENNReal.Tendsto.const_mul (a:=(547:ℝ≥0∞))
    ((tendsto_const_nhds (x:=R)).add hc) (.inr (by finiteness))
  rw [add_zero] at hlim
  have h : optRel (productLaw F) ≤ 547 * R := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact relaxed_eps hQ F hf hh ε hε
  refine ((info_le _).trans h).trans ((mul_le_mul_right (sym_inequality F hf.1) 547).trans ?_)
  rw [← mul_assoc]; norm_num


end

section
variable {ι : Type} [Fintype ι]

private lemma paired_upper {M : Menu ι} (hm : ValidMenu M) (v : Values ι) :
    menuPayment true (symmetrize M) v ≤ (menuPayment false M v + menuPayment false M (-v))/2 := by
  obtain ⟨x,hx,_,px,bx⟩ := winner false ⟨_, hm.1.1⟩ v
  obtain ⟨y,hy,_,py,by'⟩ := winner false ⟨_, hm.1.1⟩ (-v)
  have hm' := sym_valid hm
  obtain ⟨e,he,_,pe,be⟩ := winner true ⟨_, hm'.1.1⟩ v
  rw [← pe, ← px, ← py]
  have hzero : 0 ≤ (x.2 + y.2)/2 := div_nonneg (add_nonneg (hm.2 x hx).1 (hm.2 y hy).1) (by norm_num)
  rcases le_or_gt e.2 0 with h | h
  · exact h.trans hzero
  have hbest : payoff false v (pairEntry x y) ≤ binaryValue v e.1 - e.2 :=
    le_trans (sub_le_sub_right (le_max_of_le_left (le_max_left _ _)) _) ((be _ (pair_mem hx hy)).1)
  have pairBound (z : Values ι × ℝ) (hz : z ∈ symmetrize M)
      (hu : payoff false v (pairEntry x y) ≤ payoff false v z) : z.2 ≤ (x.2 + y.2)/2 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := split_pair hz
    rw [pair_util, pair_util] at hu
    obtain ⟨h1, k1⟩ := bx a ha
    obtain ⟨h2, k2⟩ := by' b hb
    exact div_le_div_of_nonneg_right (add_le_add (k1 (by linarith)) (k2 (by linarith))) (by norm_num)
  have hor : binaryValue v e.1 = dot v e.1 ∨ binaryValue v e.1 = dot v (1-e.1) := by
    have hout : max (∑ i,v i) 0 ≤ binaryValue v e.1 - e.2 := by
      apply le_trans _ ((be _ hm'.1.1).1)
      change _ ≤ binaryValue v 0 - 0
      rw [sub_zero]; exact le_max_right _ _
    have hgt : max (∑ i,v i) 0 < binaryValue v e.1 := by linarith
    unfold binaryValue at hgt ⊢
    rw [max_eq_left (le_of_not_gt fun h' => by rw [max_eq_right h'.le] at hgt; exact hgt.false)]
    exact max_choice _ _
  rcases hor with hu | hu
  · rw [hu] at hbest; exact pairBound e he hbest
  · rw [hu] at hbest; exact pairBound (1 - e.1, e.2) (sym_reverse M e he) hbest

variable {k n : ℕ}

private lemma growth (hk : 1 ≤ k) : 1 < growthR k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold growthR; linarith [one_div_pos.mpr hp]

private lemma largeA (hk : 1 ≤ k) : 2 < baseA k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9] : 2 < Real.exp 1) (Real.exp_le_exp.mpr hk')

private lemma largeB (hk : 1 ≤ k) : 2 * baseA k < baseB k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : baseB k = baseA k * Real.exp 1 := by
    rw [baseB, baseA, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, growthR,
      show (k:ℝ) * (1 + 1/(k:ℝ)) = k+1 by field_simp, Real.exp_add]
  rw [he, mul_comm 2]
  exact mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _)

private lemma sigma_bounds (hk : 1 ≤ k) : 1/2 ≤ sigma k ∧ sigma k < 1 := by
  have hb : 0 < baseB k - 1 := by linarith [largeA hk, largeB hk]
  rw [sigma, le_div_iff₀ hb, div_lt_one hb]
  constructor <;> linarith [largeA hk, largeB hk]

private lemma omega_ge (hk : 1 ≤ k) {i : ℕ} (hi : i ≤ n) : 1 ≤ omega k n i := by
  have hg := growth hk
  have h : ⌈(i:ℝ)/growthR k⌉ ≤ (n:ℤ) := by
    apply Int.ceil_le.mpr
    rw [Int.cast_natCast]
    exact (div_le_self (Nat.cast_nonneg _) hg.le).trans (by exact_mod_cast hi)
  have he : (⌈(i:ℝ)/growthR k⌉ : ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  unfold omega; linarith

private lemma omega_step (hk : 1 ≤ k) {i : ℕ} (hi : i < n) :
    omega k n i ≤ 2 * omega k n (i+1) := by
  have hg := growth hk
  have h : ((i+1:ℕ):ℝ)/growthR k ≤ (i:ℝ)/growthR k + 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add le_rfl (div_le_self zero_le_one hg.le)
  have he := Int.ceil_mono h
  rw [Int.ceil_add_one] at he
  have ht := (Int.cast_le (R := ℝ)).mpr he
  rw [Int.cast_add, Int.cast_one] at ht
  have hpos := omega_ge hk hi (n := n)
  unfold omega at *
  linarith

private lemma mass_positive (hk : 1 ≤ k) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ n) : 0 ≤ massX k n i := by
  have ha : 0 < baseA k := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ho (j : ℕ) (hj : j ≤ n) : 0 < omega k n j := by linarith [omega_ge hk hj]
  rw [massX]
  split_ifs with hlt
  · rw [sub_nonneg, survivalX, survivalX, pow_succ]
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos ha _) (ho _ hi))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((omega_step hk hlt).trans
      (mul_le_mul_of_nonneg_right (largeA hk).le (ho (i+1) hlt).le)) (pow_nonneg ha.le _)
  · exact div_nonneg (by positivity) (mul_nonneg (pow_nonneg ha.le _) (ho n le_rfl).le)

private lemma mass_tail {i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.Icc i n, massX k n j = survivalX k n i := by
  rw [← Finset.sum_Ico_add_eq_sum_Icc hi]
  have he : (∑ j ∈ Finset.Ico i n, massX k n j) = survivalX k n i - survivalX k n n := by
    have ht := Finset.sum_Ico_sub (fun j => - survivalX k n j) hi
    simp only [neg_sub_neg] at ht
    rw [← ht]
    exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_Ico.mp hj).2
  rw [he, massX, if_neg (lt_irrefl n)]
  ring

private lemma mass_one (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, massX k n j = 1 := by
  have ha : 0 < baseA k := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg : 0 < growthR k := by linarith [growth hk]
  have hc : ⌈1 / growthR k⌉ = 1 := by
    have h1 := Int.ceil_pos.mpr (one_div_pos.mpr hg)
    have h2 : ⌈1 / growthR k⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using div_le_self zero_le_one (growth hk).le)
    omega
  rw [mass_tail hn, survivalX, omega, Nat.cast_one, hc, Int.cast_one, sub_add_cancel, pow_one]
  exact div_self (by positivity)

private lemma uniform_tail {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (∑ _ ∈ Finset.Icc i n, 1 / (n:ℝ)) = (n-i+1 : ℝ)/n := by
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma finite_atoms (n : ℕ) (a : ℝ) (w : ℕ → ℝ) (ha : 0 < a)
    (hw : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hs : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    PositiveFiniteLaw (∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (w i) • Measure.dirac (a ^ i)) := by
  classical
  let U := (Finset.Icc 1 n).image (fun i => a ^ i)
  refine ⟨⟨?_⟩, U, ?_, ?_⟩
  · rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw, hs, ENNReal.ofReal_one]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact pow_pos ha _
  · rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hx : a ^ i ∈ U := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem
      (show a^i ∉ (↑U : Set ℝ)ᶜ from not_not.mpr hx), smul_zero]

private lemma lawX (hk : 1 ≤ k) (hn : 1 ≤ n) : PositiveFiniteLaw (familyX k n) :=
  finite_atoms n (baseA k) (massX k n) (Real.exp_pos _) (fun _ hi =>
    mass_positive hk hn (Finset.mem_Icc.mp hi).2) (mass_one hk hn)

private lemma lawY (hk : 1 ≤ k) (hn : 1 ≤ n) : PositiveFiniteLaw (familyY k n) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  apply finite_atoms n (baseB k) (fun _ => 1 / (n:ℝ)) (by linarith [largeA hk, largeB hk])
    (fun _ _ => by positivity)
  rw [uniform_tail le_rfl hn, Nat.cast_one, sub_add_cancel, div_self hn0.ne']

private lemma fam_probs {X Y : Measure ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y] :
    ∀ i, IsProbabilityMeasure (oppositeLaw X Y i) := by
  intro i
  unfold oppositeLaw
  split
  · infer_instance
  · exact Measure.isProbabilityMeasure_map (by fun_prop)

private lemma cutoff (a p : ℝ) (ha : 1 < a) (hn : 1 ≤ n) (hp : p ≤ a^n) :
    ∃ i ∈ Finset.Icc 1 n, p ≤ a^i ∧ (∀ j ∈ Finset.Icc 1 n, p ≤ a^j ↔ i ≤ j) := by
  let S := (Finset.Icc 1 n).filter (fun i => p ≤ a^i)
  have h : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hp⟩
  obtain ⟨i, hi, hm⟩ := S.exists_min_image id ⟨_, h⟩
  obtain ⟨hin, hip⟩ := Finset.mem_filter.mp hi
  exact ⟨i, hin, hip, fun j hj => ⟨fun h => hm j (Finset.mem_filter.mpr ⟨hj,h⟩),
    fun h => hip.trans (pow_le_pow_right₀ ha.le h)⟩⟩

private lemma atoms_tail {a p : ℝ} (w : ℕ → ℝ) (hw : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    {i : ℕ} (hi : 1 ≤ i) (h : ∀ j ∈ Finset.Icc 1 n, p ≤ a^j ↔ i ≤ j) :
    (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (w j) • Measure.dirac (a ^ j)) (Set.Ici p) =
      ENNReal.ofReal (∑ j ∈ Finset.Icc i n, w j) := by
  have hs : Finset.Icc i n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc hi le_rfl
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun j hj => hw j (hs hj))]
  symm
  refine Finset.sum_subset_zero_on_sdiff hs ?_ ?_
  · intro j hj
    obtain ⟨hj, hno⟩ := Finset.mem_sdiff.mp hj
    have hn : a^j ∉ Set.Ici p := fun hp => hno (Finset.mem_Icc.mpr
      ⟨(h j hj).mp hp,(Finset.mem_Icc.mp hj).2⟩)
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hn, smul_zero]
  · intro j hj
    have hp : a^j ∈ Set.Ici p := (h j (hs hj)).mpr (Finset.mem_Icc.mp hj).1
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem hp, smul_eq_mul, mul_one]

private lemma atoms_zero {a p : ℝ} (w : ℕ → ℝ) (ha : 1 < a) (hp : a^n < p) :
    (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (w j) • Measure.dirac (a ^ j)) (Set.Ici p) = 0 := by
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h : a^j ∉ Set.Ici p := not_le.mpr ((pow_le_pow_right₀ ha.le (Finset.mem_Icc.mp hj).2).trans_lt hp)
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem h, smul_zero]

private lemma Bexp (hk : 1 ≤ k) : baseB k = Real.exp ((k:ℝ)+1) := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [baseB, baseA, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, growthR,
    show (k:ℝ) * (1 + 1/(k:ℝ)) = k+1 by field_simp]

private lemma exponent_order (hk : 1 ≤ k) (i j : ℕ) (h : baseA k ^ i ≤ baseB k ^ j) :
    ⌈(i:ℝ)/growthR k⌉ ≤ (j:ℤ) := by
  have ha : 1 < baseA k := by linarith [largeA hk]
  have hg : 0 < growthR k := by linarith [growth hk]
  rw [Int.ceil_le, Int.cast_natCast, div_le_iff₀ hg, mul_comm]
  by_contra! hn
  rw [baseB, ← Real.rpow_mul_natCast (zero_le_one.trans ha.le), ← Real.rpow_natCast] at h
  exact (Real.rpow_lt_rpow_of_exponent_lt ha hn).not_ge h

private lemma exponent_gap (hk : 1 ≤ k) (i j : ℕ) (h : (j:ℤ) < ⌈(i:ℝ)/growthR k⌉) :
    2 * baseB k ^ j ≤ baseA k ^ i := by
  have he : baseB k ^ j < baseA k ^ i := lt_of_not_ge fun e => h.not_ge (exponent_order hk _ _ e)
  rw [Bexp hk, baseA, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp] at he
  have hnat : j * (k+1) < i*k := by exact_mod_cast he
  have hgap : (1:ℝ) + (j:ℝ)*(k+1) ≤ (i:ℝ)*k := by
    exact_mod_cast (show 1+j*(k+1) ≤ i*k by omega)
  rw [Bexp hk, baseA, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply le_trans _ (Real.exp_le_exp.mpr hgap)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le

private lemma reserve_bound (h : FamilyParameters k n) (p : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal p * familyX k n (Set.Ici p) * familyY k n (Set.Ici p) ≤ ENNReal.ofReal (baseA k) := by
  have hk := h.1
  have hn := h.2.1
  have ha : 1 < baseA k := by linarith [largeA hk]
  have hb : 1 < baseB k := by linarith [largeA hk, largeB hk]
  have ha0 : 0 < baseA k := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases le_or_gt p (baseA k ^ n) with hpx | hpx
  case inr =>
    rw [familyX, atoms_zero _ ha hpx, mul_zero, zero_mul]; exact bot_le
  rcases le_or_gt p (baseB k ^ n) with hpy | hpy
  case inr =>
    rw [familyY, atoms_zero _ hb hpy, mul_zero]; exact bot_le
  obtain ⟨i,hi,hip,hci⟩ := cutoff _ _ ha hn hpx
  obtain ⟨j,hj,hjp,hcj⟩ := cutoff _ _ hb hn hpy
  obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1,hjn⟩ := Finset.mem_Icc.mp hj
  have h1 : ⌈(i:ℝ)/growthR k⌉ ≤ (j:ℤ)+1 := by
    by_cases h : i = 1
    · subst i
      have h1 : ⌈((1:ℕ):ℝ)/growthR k⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using div_le_self zero_le_one (growth hk).le)
      omega
    have hlow : baseA k ^ (i-1) < p := by
      by_contra! e
      have := (hci (i-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).mp e
      omega
    have hv : baseA k ^ i ≤ baseB k ^ (j+1) := by
      rw [show i = i-1+1 from (Nat.sub_add_cancel hi1).symm, pow_succ, pow_succ]
      exact mul_le_mul (hlow.le.trans hjp) (by linarith [largeB hk]) ha0.le (pow_nonneg (by linarith) _)
    simpa using exponent_order hk i (j+1) hv
  have ho := omega_ge hk hin
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hjn
  have hmass : p * ((n:ℝ)-j+1) ≤ baseA k ^ i * omega k n i := by
    rcases le_or_gt (⌈(i:ℝ)/growthR k⌉) (j:ℤ) with hc | hc
    · have hcast := (Int.cast_le (R := ℝ)).mpr hc
      rw [Int.cast_natCast] at hcast
      exact mul_le_mul hip (by unfold omega; linarith) (by linarith) (pow_pos ha0 _).le
    have hcast := (Int.cast_le (R := ℝ)).mpr h1
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hcast
    have hw : (n:ℝ)-j+1 ≤ 2*omega k n i := by unfold omega at *; linarith
    apply le_trans (mul_le_mul_of_nonneg_left hw hp)
    rw [← mul_assoc, mul_comm p]
    exact mul_le_mul_of_nonneg_right (by linarith [exponent_gap hk i j hc]) (by linarith)
  have hr : 0 < omega k n i := by linarith
  have hxp : 0 ≤ survivalX k n i := div_nonneg (by positivity) (by positivity)
  rw [familyX, familyY, atoms_tail _ (fun _ ht => mass_positive hk hn (Finset.mem_Icc.mp ht).2) hi1 hci,
    atoms_tail _ (fun _ _ => by positivity) hj1 hcj, mass_tail hin, uniform_tail hj1 hjn,
    ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (mul_nonneg hp hxp)]
  apply ENNReal.ofReal_le_ofReal
  rw [survivalX]
  field_simp
  linarith

private def good (p : ℝ) := {v : Values (Fin 2) | p ≤ v 0 ∧ p ≤ -v 1}

private lemma good_meas (p : ℝ) : MeasurableSet (good p) := by unfold good; measurability

private def payAt (p : ℝ) (v : Values (Fin 2)) := (good p).indicator (fun _ => ENNReal.ofReal p) v

private lemma unit_pay (p : Values (Fin 2)) (hp : ∀ i, 0 ≤ p i) (v : Values (Fin 2))
    (h0 : 0 ≤ v 0) (h1 : v 1 ≤ 0) :
    ENNReal.ofReal (menuPayment false (activation p) v) ≤ payAt (p 0) v ∧
    ENNReal.ofReal (menuPayment false (deactivation p) v) ≤ payAt (p 1) v := by
  classical
  have only (M : Menu (Fin 2)) (hf : HasFree M) (c : ℝ)
      (hmem : ∀ e ∈ M, 0 < e.2 → e.1 0 ∈ ({0,1} : Set ℝ) ∧ e.1 1 ∈ ({0,1} : Set ℝ) ∧
        (e.1 0 = 1 → e.1 1 = 0 → e.2 = c)) :
      ENNReal.ofReal (menuPayment false M v) ≤ payAt c v := by
    obtain ⟨e,he,_,hp',hb⟩ := winner false ⟨_,hf.1⟩ v
    rw [← hp']
    rcases le_or_gt e.2 0 with hn | hn
    · rw [ENNReal.ofReal_of_nonpos hn]; exact bot_le
    have hz := (hb _ hf.1).1
    have ho := (hb _ hf.2).1
    simp [payoff, dot, Fin.sum_univ_two] at hz ho
    obtain ⟨ha,hb',hc⟩ := hmem e he hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb'
    have he0 : e.1 0 = 1 := by
      rcases ha with a | a
      · rcases hb' with b | b <;> rw [a,b] at hz <;> linarith
      exact a
    have he1 : e.1 1 = 0 := by
      rcases hb' with b | b
      · exact b
      rw [he0,b] at ho; linarith
    rw [he0,he1,hc he0 he1] at hz ho
    rw [hc he0 he1, payAt, Set.indicator_of_mem (show v ∈ good c from ⟨by linarith,by linarith⟩)]
  constructor
  · apply only _ (valid_activation hp).1
    intro e he hn
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · by_cases h : 0 ∈ T <;> by_cases h' : 1 ∈ T <;> simp [h,h']
      have ht : T = {0} := by ext i; fin_cases i <;> simp_all
      rw [ht]; simp
    · exact (lt_irrefl _ hn).elim
    · exact (lt_irrefl _ hn).elim
  · apply only _ (deact_free p)
    intro e he hn
    rw [deactivation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · by_cases h : 0 ∈ T <;> by_cases h' : 1 ∈ T <;> simp [h,h']
      have ht : T = {0} := by ext i; fin_cases i <;> simp_all
      rw [ht]; simp
    · exact (lt_irrefl _ hn).elim
    · exact (lt_irrefl _ hn).elim

private lemma two_good {X Y : Measure ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y] (p : ℝ) :
    productLaw (oppositeLaw X Y) (good p) = X (Set.Ici p) * Y (Set.Ici p) := by
  have := fam_probs (X := X) (Y := Y)
  let B (i : Fin 2) := if i = 0 then Set.Ici p else Set.Iic (-p)
  have h : good p = Set.univ.pi B := by
    ext v
    simp [Set.mem_pi, good, B, Fin.forall_fin_two]
    intro; constructor <;> intro <;> linarith
  rw [h, productLaw, Measure.pi_pi, Fin.prod_univ_two]
  have he : (fun y : ℝ => -y) ⁻¹' Set.Iic (-p) = Set.Ici p := by ext; simp
  simp only [oppositeLaw, B, show (1:Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, he]

private lemma nonneg_ae {X : Measure ℝ} (hx : PositiveFiniteLaw X) : ∀ᵐ x ∂X, 0 ≤ x := by
  obtain ⟨_,A,hA,h0⟩ := hx
  filter_upwards [show ∀ᵐ x ∂X, x ∈ (A : Set ℝ) from mem_ae_iff.mpr h0] with x hx
  exact (hA _ hx).le

private lemma benchmark_eq {X Y : Measure ℝ} (hx : PositiveFiniteLaw X) (hy : PositiveFiniteLaw Y)
    (a : ℝ≥0∞) (hub : ∀ p : ℝ, 0 ≤ p → ENNReal.ofReal p * X (Set.Ici p) * Y (Set.Ici p) ≤ a)
    (ht : ∃ p : ℝ, 0 ≤ p ∧ ENNReal.ofReal p * X (Set.Ici p) * Y (Set.Ici p) = a) :
    benchmark (productLaw (oppositeLaw X Y)) = a ∧ benchmarkSym (productLaw (oppositeLaw X Y)) = a := by
  classical
  have := hx.1
  have := hy.1
  have := fam_probs (X := X) (Y := Y)
  let F := productLaw (oppositeLaw X Y)
  have hae : ∀ᵐ v ∂F, 0 ≤ v 0 ∧ v 1 ≤ 0 := by
    apply Filter.Eventually.and
    · apply (Measure.quasiMeasurePreserving_eval (oppositeLaw X Y) 0).ae
      simpa [oppositeLaw] using nonneg_ae hx
    · refine (Measure.quasiMeasurePreserving_eval (oppositeLaw X Y) 1).ae
        (show ∀ᵐ x ∂oppositeLaw X Y 1, x ≤ 0 from ?_)
      simp only [oppositeLaw, show (1:Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact ae_map_iff (by fun_prop) measurableSet_Iic |>.mpr ((nonneg_ae hy).mono (fun x hx => neg_nonpos.mpr hx))
  have valid (p : ℝ) (hp : 0 ≤ p) : (∫⁻ v, payAt p v ∂F) ≤ a := by
    unfold payAt F
    rw [lintegral_indicator_const (good_meas p), two_good, ← mul_assoc]
    exact hub p hp
  have full (p : ℝ) : F {v | p ≤ positiveTotal v ∧ p ≤ negativeTotal v} = X (Set.Ici p) * Y (Set.Ici p) := by
    rw [← two_good]
    apply measure_congr
    filter_upwards [hae] with v hv
    apply propext
    change (p ≤ positiveTotal v ∧ p ≤ negativeTotal v) ↔ p ≤ v 0 ∧ p ≤ -v 1
    simp [positiveTotal, negativeTotal, Fin.sum_univ_two, max_eq_left hv.1,
      max_eq_right hv.2, max_eq_left (neg_nonneg.mpr hv.2), max_eq_right (neg_nonpos.mpr hv.1)]
  have hf : fullRev F = a := by
    apply le_antisymm
    · refine iSup_le fun p => iSup_le fun hp => ?_
      rw [full, ← mul_assoc]; exact hub p hp
    obtain ⟨p,hp,h⟩ := ht
    refine le_iSup_of_le p (le_iSup_of_le hp ?_)
    rw [full, ← mul_assoc, h]
  have hp : sRevPlus F ≤ a := by
    refine iSup_le fun p => iSup_le fun h => ?_
    exact le_trans (lintegral_mono_ae (hae.mono fun v hv => (unit_pay p h v hv.1 hv.2).1)) (valid _ (h 0))
  have hn : sRevMinus F ≤ a := by
    refine iSup_le fun p => iSup_le fun h => ?_
    exact le_trans (lintegral_mono_ae (hae.mono fun v hv => (unit_pay p h v hv.1 hv.2).2)) (valid _ (h 1))
  have hs : sRevSym F ≤ a := by
    refine iSup_le fun p => iSup_le fun h => ?_
    calc
      _ ≤ ∫⁻ v, (payAt (p 0) v + payAt (p 1) v) * (2:ℝ≥0∞)⁻¹ ∂F := by
        apply lintegral_mono_ae
        filter_upwards [hae] with v hv
        obtain ⟨ha,hb⟩ := unit_pay p h v hv.1 hv.2
        apply le_trans (ENNReal.ofReal_le_ofReal (paired_upper (valid_activation h) v))
        rw [deact_payment, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
        norm_num only [ENNReal.ofReal_ofNat, div_eq_mul_inv]
        exact mul_le_mul_left (le_trans ENNReal.ofReal_add_le (add_le_add ha hb)) _
      _ ≤ a := by
        have hm : Measurable (payAt (p 0)) := measurable_const.indicator (good_meas _)
        rw [lintegral_mul_const' _ _ (by finiteness), lintegral_add_left hm, ← div_eq_mul_inv,
          ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two]
        exact add_le_add (valid _ (h 0)) (valid _ (h 1))
  change benchmark F = a ∧ benchmarkSym F = a
  rw [benchmark, benchmarkSym, sRevBoth, hf, max_eq_right (max_le hp hn), max_eq_right hs]
  exact ⟨rfl,rfl⟩

private lemma simple_exact (k n : ℕ) (h : FamilyParameters k n) :
    PositiveFiniteLaw (familyX k n) ∧ PositiveFiniteLaw (familyY k n) ∧
    (∀ i ∈ Finset.Icc 1 n, 0 ≤ massX k n i) ∧
    (∑ i ∈ Finset.Icc 1 n, massX k n i) = 1 ∧
    (∀ p : ℝ, 0 ≤ p →
      ENNReal.ofReal p * familyX k n (Set.Ici p) * familyY k n (Set.Ici p) ≤ ENNReal.ofReal (baseA k)) ∧
    (∃ p : ℝ, 0 ≤ p ∧
      ENNReal.ofReal p * familyX k n (Set.Ici p) * familyY k n (Set.Ici p) = ENNReal.ofReal (baseA k)) ∧
    benchmark (familyLaw k n) = ENNReal.ofReal (baseA k) ∧
    benchmarkSym (familyLaw k n) = ENNReal.ofReal (baseA k) := by
  have hk := h.1
  have hn := h.2.1
  have hx := lawX hk hn
  have hy := lawY hk hn
  have ht : ∃ p : ℝ, 0 ≤ p ∧ ENNReal.ofReal p * familyX k n (Set.Ici p) *
      familyY k n (Set.Ici p) = ENNReal.ofReal (baseA k) := by
    have ha := largeA hk
    have hb := largeB hk
    refine ⟨baseA k, by linarith, ?_⟩
    have hu {a : ℝ} (ha' : baseA k ≤ a) (w : ℕ → ℝ)
        (hw : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hs : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
        (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (w j) • Measure.dirac (a ^ j))
          (Set.Ici (baseA k)) = 1 := by
      rw [atoms_tail w hw (i := 1) le_rfl ?_, hs, ENNReal.ofReal_one]
      intro j hj
      refine ⟨fun _ => (Finset.mem_Icc.mp hj).1, fun h1 => ha'.trans ?_⟩
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ a) h1
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [familyX, familyY, hu le_rfl _ (fun _ hi => mass_positive hk hn (Finset.mem_Icc.mp hi).2)
      (mass_one hk hn), hu (by linarith : baseA k ≤ baseB k) _ (fun _ _ => by positivity)
      (by rw [uniform_tail le_rfl hn, Nat.cast_one, sub_add_cancel, div_self hn0.ne']), mul_one, mul_one]
  exact ⟨hx,hy,fun _ hi => mass_positive hk hn (Finset.mem_Icc.mp hi).2,mass_one hk hn,
    reserve_bound h,ht,benchmark_eq hx hy _ (reserve_bound h) ht⟩

private def slopeD (k i : ℕ) := (baseA k - 1) / (baseB k - 1) *
    (baseA k) ^ (-(growthR k - 1) * (i : ℝ))

private lemma slope_pos (hk : 1 ≤ k) (i : ℕ) : 0 < slopeD k i := by
  have ha := largeA hk
  have hb := largeB hk
  exact mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)

private lemma slope_anti (hk : 1 ≤ k) : StrictAnti (slopeD k) := by
  intro i j hij
  have ha := largeA hk
  have hb := largeB hk
  have hn : -(growthR k - 1) < 0 := by linarith [growth hk]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by linarith)
    (mul_lt_mul_of_neg_left (by exact_mod_cast hij) hn)) (div_pos (by linarith) (by linarith))

private lemma slope_le (hk : 1 ≤ k) (i : ℕ) : slopeD k i ≤ 1 := by
  apply (slope_anti hk).antitone (Nat.zero_le i) |>.trans
  have hb : 0 < baseB k - 1 := by linarith [largeA hk, largeB hk]
  simp only [slopeD, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, div_le_one hb]
  linarith [largeA hk, largeB hk]

private lemma diag_eq (hk : 1 ≤ k) (i : ℕ) :
    baseB k ^ i * slopeD k i = (baseA k - 1) / (baseB k - 1) * baseA k ^ i := by
  have ha : 0 < baseA k := Real.exp_pos _
  have he : baseB k ^ i * (baseA k) ^ (-(growthR k - 1) * (i : ℝ)) = baseA k ^ i := by
    rw [baseB, ← Real.rpow_mul_natCast ha.le, ← Real.rpow_add ha,
      show growthR k * (i:ℝ) + -(growthR k - 1) * (i:ℝ) = i by ring, Real.rpow_natCast]
  rw [slopeD, mul_left_comm, he]

private lemma diag_peak (hk : 1 ≤ k) (j : ℕ) :
    let F := fun i : ℕ => baseA k ^ i - baseB k ^ i * slopeD k j
    F j = sigma k * baseA k ^ j ∧ (∀ i, F i ≤ F j) ∧ (∀ i, i < j → F i < F j) := by
  intro F
  have ha := largeA hk
  have hb := largeB hk
  have hb' : 0 < baseB k - 1 := by linarith
  have diff (i : ℕ) : F (i+1) - F i =
      (baseB k - 1) * baseB k ^ i * (slopeD k i - slopeD k j) := by
    have he := diag_eq hk i
    have hge : (baseB k - 1) * (baseB k ^ i * slopeD k i) = (baseA k - 1) * baseA k ^ i := by
      rw [he]; field_simp
    unfold F
    rw [pow_succ, pow_succ]
    linear_combination -hge
  have hpos (i : ℕ) : 0 < (baseB k - 1) * baseB k ^ i :=
    mul_pos hb' (pow_pos (by linarith) _)
  have left (i : ℕ) (hi : i < j) : F i < F j := by
    have hinc (x : ℕ) (hx : x < j) : F x < F (x+1) := by
      rw [← sub_pos, diff]
      exact mul_pos (hpos x) (sub_pos.mpr (slope_anti hk hx))
    apply (hinc i hi).trans_le
    exact Nat.decreasingInduction (motive := fun m _ => F m ≤ F j)
      (fun m hm ih => (hinc m hm).le.trans ih) le_rfl hi
  refine ⟨?_, ?_, left⟩
  · unfold F
    rw [diag_eq hk, sigma]
    field_simp
    ring
  intro i
  rcases lt_or_ge i j with h | h
  · exact (left i h).le
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ ih
    rw [← sub_nonpos, diff]
    exact mul_nonpos_of_nonneg_of_nonpos (hpos i).le (sub_nonpos.mpr ((slope_anti hk).antitone hi))

private lemma price_pos (hk : 1 ≤ k) (n i : ℕ) : 0 < diagonalPrice k n i := by
  have ha : 0 < baseA k := Real.exp_pos _
  have hs : 0 < sigma k := by linarith [(sigma_bounds hk).1]
  unfold diagonalPrice; split <;> positivity

private lemma price_le (hk : 1 ≤ k) {i j : ℕ} (hji : j ≤ i) :
    diagonalPrice k n j ≤ diagonalPrice k n i := by
  have ha : 1 < baseA k := by linarith [largeA hk]
  have hs : 0 ≤ sigma k := by linarith [(sigma_bounds hk).1]
  unfold diagonalPrice
  split_ifs with a b b
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hji) hs
  · exact (mul_le_of_le_one_left (pow_nonneg (le_trans zero_le_one ha.le) _)
      (sigma_bounds hk).2.le).trans (pow_le_pow_right₀ ha.le a.le)
  · omega
  · exact le_rfl

private lemma allocB (hk : 1 ≤ k) (n i : ℕ) :
    diagonalAllocation k n i 1 ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : i < n
  · simpa [diagonalAllocation,h,slopeD] using
      (show slopeD k i ∈ Set.Icc (0:ℝ) 1 from ⟨(slope_pos hk i).le, slope_le hk i⟩)
  · simp [diagonalAllocation,h]

private lemma validD (hk : 1 ≤ k) (n : ℕ) : ValidMenu (diagonalMenu k n) := by
  classical
  refine ⟨by simp [HasFree, diagonalMenu], ?_⟩
  intro e he
  rw [diagonalMenu, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with ⟨i, _, rfl⟩ | rfl | rfl
  · refine ⟨(price_pos hk _ _).le, fun j => ?_⟩
    fin_cases j
    · simp [diagonalAllocation]
    · exact allocB hk n i
  · simp
  · simp

private lemma ordinaryD (hk : 1 ≤ k) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    let u := baseA k ^ i - baseB k ^ i * diagonalAllocation k n j 1 - diagonalPrice k n j
    u ≤ 0 ∧ (u = 0 → j ≤ i) ∧ (i = j → u = 0) := by
  intro u
  rcases hj.eq_or_lt with rfl | hj'
  · have h : u = baseA k ^ i - baseA k ^ j := by simp [u, diagonalPrice, diagonalAllocation]
    rw [h]
    have ha : 1 < baseA k := by linarith [largeA hk]
    refine ⟨sub_nonpos.mpr (pow_le_pow_right₀ ha.le hi), ?_, by rintro rfl; ring⟩
    intro he
    exact le_of_not_gt fun hij => (sub_neg.mpr (pow_lt_pow_right₀ ha hij)).ne he
  · obtain ⟨he, hle, hlt⟩ := diag_peak hk j
    have h : u = (baseA k ^ i - baseB k ^ i * slopeD k j) -
        (baseA k ^ j - baseB k ^ j * slopeD k j) := by
      dsimp only at he
      rw [he]; simp [u, diagonalPrice, diagonalAllocation, hj', slopeD]
    rw [h]
    exact ⟨sub_nonpos.mpr (hle i), fun heq => le_of_not_gt fun hij =>
      (sub_neg.mpr (hlt i hij)).ne heq, by rintro rfl; ring⟩

private lemma utilityD (hk : 1 ≤ k) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    let u := binaryValue (diagonalType k i) (diagonalAllocation k n j) - diagonalPrice k n j
    u ≤ 0 ∧ (u = 0 → j ≤ i) ∧ (i = j → u = 0) := by
  intro u
  let z := baseA k ^ i - baseB k ^ i * diagonalAllocation k n j 1
  have ha : 0 < baseA k := Real.exp_pos _
  have hab : baseA k ≤ baseB k := by linarith [largeB hk]
  have hv : (∑ r, diagonalType k i r) ≤ 0 := by
    simp [diagonalType, Fin.sum_univ_two]
    exact pow_le_pow_left₀ ha.le hab i
  have hw : dot (diagonalType k i) (1-diagonalAllocation k n j) ≤ 0 := by
    have hh := mul_nonneg (pow_nonneg (ha.le.trans hab) i) (sub_nonneg.mpr (allocB hk n j).2)
    simp only [dot, Fin.sum_univ_two, Pi.sub_apply, Pi.one_apply]
    simp [diagonalType, diagonalAllocation] at hh ⊢
    linarith
  have hz : dot (diagonalType k i) (diagonalAllocation k n j) = z := by
    by_cases hjn : j < n <;> simp [z, dot, Fin.sum_univ_two, diagonalType, diagonalAllocation, sub_eq_add_neg, hjn]
  have he : u = max z 0 - diagonalPrice k n j := by
    unfold u binaryValue
    rw [hz, max_eq_right hv, max_assoc, max_eq_right hw]
  obtain ⟨hl,hj',hi'⟩ := ordinaryD hk hi hj
  have hp := price_pos hk n j
  rw [he]
  change z - diagonalPrice k n j ≤ 0 at hl
  rcases le_total 0 z with h | h
  · rw [max_eq_left h]; exact ⟨hl,hj',hi'⟩
  · rw [max_eq_right h]
    refine ⟨by linarith, by intro h; exfalso; linarith, ?_⟩
    intro heq
    have hzero : z - diagonalPrice k n j = 0 := hi' heq
    linarith

private lemma diag_implements (k n : ℕ) (h : FamilyParameters k n) :
    ValidMenu (diagonalMenu k n) ∧ ImplementsMenu (diagonalMenu k n) ∧
    ∀ i ∈ Finset.Icc 1 n,
      binaryValue (diagonalType k i) (diagonalAllocation k n i) - diagonalPrice k n i = 0 ∧
      outside (diagonalType k i) ≤ 0 ∧
      (∀ e ∈ diagonalMenu k n,
        binaryValue (diagonalType k i) e.1 - e.2 ≤ 0) ∧
      menuPayment true (diagonalMenu k n) (diagonalType k i) = diagonalPrice k n i := by
  classical
  have hk := h.1
  have hm := validD hk n
  refine ⟨hm, menu_implementation hm, ?_⟩
  intro i hi
  have hin := (Finset.mem_Icc.mp hi).2
  have hu := (utilityD hk hin hin).2.2 rfl
  have ha : 0 < baseA k := Real.exp_pos _
  have hab : baseA k ≤ baseB k := by linarith [largeB hk]
  have hv : (∑ r, diagonalType k i r) ≤ 0 := by
    simp [diagonalType, Fin.sum_univ_two]
    exact pow_le_pow_left₀ ha.le hab i
  let d := (diagonalAllocation k n i, diagonalPrice k n i)
  have hd : d ∈ diagonalMenu k n := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have he : payoff true (diagonalType k i) d = 0 := hu
  have hfree (v : Values (Fin 2)) (h : (∑ j, v j) ≤ 0) :
      binaryValue v 0 = 0 ∧ binaryValue v 1 = 0 := by
    rw [Fin.sum_univ_two] at h
    simp [binaryValue, dot, max_eq_left h, max_eq_right h, h]
  have hbest (e : Values (Fin 2) × ℝ) (he' : e ∈ diagonalMenu k n) :
      prefers true (diagonalType k i) e d := by
    rw [prefers, he]
    rw [diagonalMenu, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at he'
    rcases he' with ⟨j,hj,rfl⟩ | rfl | rfl
    · obtain ⟨hle, htie, _⟩ := utilityD hk hin (Finset.mem_Icc.mp hj).2
      exact ⟨hle, fun heq => price_le hk (htie heq)⟩
    · exact ⟨by simp [payoff, (hfree _ hv).1], fun _ => (price_pos hk n i).le⟩
    · exact ⟨by simp [payoff, (hfree _ hv).2], fun _ => (price_pos hk n i).le⟩
  exact ⟨hu, max_le le_rfl hv, fun e he' => (hbest _ he').1.trans he.le,
    (best_spec hd hbest).2⟩

private lemma diagonal_closed (h : FamilyParameters k n) : diagonalRevenue k n = diagonalClosedForm k n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.2.1
  have ha : 0 < baseA k := Real.exp_pos _
  have ho (i : ℕ) (hi : i ≤ n) : 0 < omega k n i := by linarith [omega_ge h.1 hi]
  rw [diagonalRevenue, diagonalClosedForm, ← Finset.sum_Ico_add_eq_sum_Icc h.2.1, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_Ico.mp hi).2
    have ho1 := ho i hi'.le
    have ho2 := ho (i+1) hi'
    rw [diagonalPrice, if_pos hi', massX, if_pos hi', survivalX, survivalX, pow_succ]
    field_simp
  · have ho1 := ho n le_rfl
    rw [diagonalPrice, if_neg (lt_irrefl n), massX, if_neg (lt_irrefl n), survivalX]
    field_simp

private lemma atom_bound (a : ℝ) (w : ℕ → ℝ) {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    ENNReal.ofReal (w i) ≤
      (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (w j) • Measure.dirac (a ^ j)) {a ^ i} := by
  rw [Measure.finsetSum_apply]
  apply le_trans _ (Finset.single_le_sum (fun j _ => bot_le) hi)
  rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one]

private lemma diag_mass (h : FamilyParameters k n) {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    ENNReal.ofReal (massX k n i / (n:ℝ)) ≤ familyLaw k n {diagonalType k i} := by
  have := (lawX h.1 h.2.1).1
  have := (lawY h.1 h.2.1).1
  have := fam_probs (X := familyX k n) (Y := familyY k n)
  rw [familyLaw, productLaw, ← Set.univ_pi_singleton (diagonalType k i), Measure.pi_pi,
    Fin.prod_univ_two]
  have hx : ENNReal.ofReal (massX k n i) ≤ familyX k n {(baseA k) ^ i} :=
    atom_bound (baseA k) (massX k n) hi
  have hy : ENNReal.ofReal (1 / (n:ℝ)) ≤ familyY k n {(baseB k) ^ i} :=
    atom_bound (baseB k) (fun _ => 1 / (n:ℝ)) hi
  have hm : (fun y : ℝ => -y) ⁻¹' {-((baseB k)^i)} = {(baseB k)^i} := by ext; simp
  simp only [oppositeLaw, diagonalType, ↓reduceIte, show (1:Fin 2) ≠ 0 by decide]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), hm]
  rw [show massX k n i / (n:ℝ) = massX k n i * (1/n) by ring,
    ENNReal.ofReal_mul (mass_positive h.1 h.2.1 (Finset.mem_Icc.mp hi).2)]
  exact mul_le_mul' hx hy

private lemma diag_revenue (k n : ℕ) (h : FamilyParameters k n) :
    ImplementsMenu (diagonalMenu k n) ∧
    diagonalRevenue k n = diagonalClosedForm k n ∧
    ENNReal.ofReal (diagonalRevenue k n) ≤ menuRevenue true (familyLaw k n) (diagonalMenu k n) ∧
    ENNReal.ofReal (diagonalRevenue k n) ≤ opt (familyLaw k n) := by
  obtain ⟨_, hm, hopt⟩ := diag_implements k n h
  have hk := h.1
  have ha : 1 < baseA k := by linarith [largeA hk]
  have hd : (↑(Finset.Icc 1 n) : Set ℕ).PairwiseDisjoint (fun i => {diagonalType k i} : ℕ → Set (Values (Fin 2))) := by
    intro i _ j _ hij
    refine Set.disjoint_singleton.mpr (fun heq => hij ?_)
    have hp := congrFun heq 0
    simp only [diagonalType, ↓reduceIte] at hp
    exact (pow_right_strictMono₀ ha).injective hp
  have hr : ENNReal.ofReal (diagonalRevenue k n) ≤ menuRevenue true (familyLaw k n) (diagonalMenu k n) := by
    let g := fun v => ENNReal.ofReal (menuPayment true (diagonalMenu k n) v)
    let A (i : ℕ) := ({diagonalType k i} : Set (Values (Fin 2)))
    refine le_trans (b := ∫⁻ v in ⋃ i ∈ Finset.Icc 1 n, A i, g v ∂familyLaw k n) ?_
      (lintegral_mono_set (Set.subset_univ _) |>.trans (by rw [Measure.restrict_univ]; exact le_rfl))
    rw [lintegral_biUnion_finset hd (fun i _ => measurableSet_singleton _) g, diagonalRevenue,
      ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (div_nonneg
        (mass_positive hk h.2.1 (Finset.mem_Icc.mp hi).2) (Nat.cast_nonneg n)) (price_pos hk n i).le)]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [lintegral_singleton, ENNReal.ofReal_mul' (price_pos hk n i).le, mul_comm]
    unfold g
    rw [(hopt i hi).2.2.2]
    exact mul_le_mul_right (diag_mass h hi) _
  refine ⟨hm, diagonal_closed h, hr, hr.trans ?_⟩
  obtain ⟨m, hmech, hpay⟩ := hm
  refine le_iSup_of_le m (le_iSup_of_le hmech ?_)
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hpay v).2.2.ge

private lemma series_lower (hk : 4 ≤ k) (hn : k ≤ n) :
    Real.log k / 8 ≤ ∑ i ∈ Finset.Ico 1 n,
      (1 / omega k n i - 1 / (baseA k * omega k n (i+1))) := by
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have ha4 : 4 ≤ baseA k := by linarith [Real.add_one_le_exp (k:ℝ), show baseA k = Real.exp k from rfl]
  let d (i : ℕ) : ℝ := n - (i:ℝ) + n / (k:ℝ) + 1
  have hd (i : ℕ) (hi : i ≤ n) : 1 ≤ d i := by
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    unfold d; linarith [div_nonneg hn0.le hk0.le]
  have bound (i : ℕ) (hi : i ≤ n) : omega k n i ≤ d i := by
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    have hg : 0 < growthR k := by linarith [growth hk1]
    have h : (i:ℝ) - n / (k:ℝ) ≤ (i:ℝ) / growthR k := by
      apply (le_div_iff₀ hg).mpr
      unfold growthR
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hi' hk0.le]
    unfold omega d
    linarith [Int.le_ceil ((i:ℝ)/growthR k)]
  have step (i : ℕ) (hi : i ∈ Finset.Ico 1 n) :
      Real.log (d i) - Real.log (d (i+1)) ≤
        4 * (1 / omega k n i - 1 / (baseA k * omega k n (i+1))) := by
    have hlt := (Finset.mem_Ico.mp hi).2
    have hd1 := hd i hlt.le
    have hd2 := hd (i+1) hlt
    have ho1 := omega_ge hk1 hlt.le
    have ho2 := omega_ge hk1 (n := n) (i := i+1) hlt
    have hd' : d i = d (i+1) + 1 := by simp only [d, Nat.cast_add, Nat.cast_one]; ring
    have hx : 0 < d i := by linarith
    have hy : 0 < d (i+1) := by linarith
    rw [← Real.log_div hx.ne' hy.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos hx hy))
    have h1 : d i / d (i+1) - 1 ≤ 2 / omega k n i := by
      rw [hd', add_div, div_self hy.ne']
      have h2 : 1/d (i+1) ≤ 2 / omega k n i := by
        rw [div_le_div_iff₀ hy (by linarith)]
        linarith [bound i hlt.le]
      linarith
    have h2 : 1 / (baseA k * omega k n (i+1)) ≤ (1 / omega k n i) / 2 := by
      rw [div_div, one_div_le_one_div (by nlinarith) (by linarith)]
      nlinarith [omega_step hk1 hlt]
    rw [show 2 / omega k n i = 2 * (1 / omega k n i) by ring] at h1
    linarith
  have hlog : Real.log k / 2 ≤ Real.log (d 1) - Real.log (d n) := by
    have h2 : 2 * Real.log 2 ≤ Real.log k := by
      have hb := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ k by linarith)
      rw [Real.log_pow] at hb
      norm_num at hb; exact hb
    have h1 : 0 < d 1 := by linarith [hd 1 hn1]
    have h2' : 0 < d n := by linarith [hd n le_rfl]
    have he : (k:ℝ)/2 ≤ d 1 / d n := by
      rw [le_div_iff₀ h2']
      simp only [d, Nat.cast_one]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hn' hk0.le]
    have h3 := Real.log_le_log (by positivity) he
    rw [Real.log_div hk0.ne' (by norm_num), Real.log_div h1.ne' h2'.ne'] at h3
    linarith
  have hs := Finset.sum_le_sum step
  rw [← Finset.mul_sum] at hs
  have ht := Finset.sum_Ico_sub (fun i => -Real.log (d i)) hn1
  simp only [neg_sub_neg] at ht
  linarith

private lemma diverges :
    ∃ c : ℝ, 0 < c ∧ ∃ kmin : ℕ, 2 ≤ kmin ∧
      ∀ k : ℕ, kmin ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        FamilyParameters k n ∧ c * Real.log (Real.log (baseA k)) ≤ diagonalRevenue k n / baseA k := by
  refine ⟨1/16, by norm_num, 4, by norm_num, ?_⟩
  intro k hk
  obtain ⟨N,hN⟩ := exists_nat_ge (1 + (1 + Real.log (baseA k)) / (baseA k - 1))
  refine ⟨max k N, ?_⟩
  intro n hn
  obtain ⟨hnk, hnN⟩ := max_le_iff.mp hn
  have hk1 : 1 ≤ k := by omega
  have h : FamilyParameters k n := ⟨hk1, by omega, hN.trans (by exact_mod_cast hnN)⟩
  refine ⟨h, ?_⟩
  have ha : 0 < baseA k := Real.exp_pos _
  have ho : 0 < omega k n n := by linarith [omega_ge hk1 (n:=n) le_rfl]
  have hl : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
  have hs := series_lower hk hnk
  have hb := mul_le_mul (sigma_bounds hk1).1 hs (by positivity) (by linarith [(sigma_bounds hk1).1])
  rw [show Real.log (baseA k) = (k:ℝ) from Real.log_exp _, diagonal_closed h, le_div_iff₀ ha]
  unfold diagonalClosedForm
  linarith [mul_le_mul_of_nonneg_left hb ha.le, div_pos ha ho]

private lemma separation (K : ℝ) (hK : 0 < K) :
    ∃ X Y : Measure ℝ, PositiveFiniteLaw X ∧ PositiveFiniteLaw Y ∧
      ENNReal.ofReal K * benchmarkSym (productLaw (oppositeLaw X Y)) < opt (productLaw (oppositeLaw X Y)) := by
  obtain ⟨c,hc,kmin,_,hlim⟩ := diverges
  obtain ⟨j, hj⟩ := exists_nat_gt (Real.exp (K/c))
  let k := max j kmin
  have hlog : K < c * Real.log (Real.log (baseA k)) := by
    rw [baseA, Real.log_exp, mul_comm, ← div_lt_iff₀ hc]
    have hk : Real.exp (K/c) < (k:ℝ) := hj.trans_le (by exact_mod_cast (le_max_left j kmin))
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log ((Real.exp_pos _).trans hk)]
    exact hk
  obtain ⟨N,hN⟩ := hlim k (le_max_right _ _)
  obtain ⟨h,hl⟩ := hN N le_rfl
  obtain ⟨hx,hy,_,_,_,_,_,hb⟩ := simple_exact k N h
  refine ⟨familyX k N, familyY k N, hx, hy, ?_⟩
  change ENNReal.ofReal K * benchmarkSym (familyLaw k N) < opt (familyLaw k N)
  rw [hb, ← ENNReal.ofReal_mul hK.le]
  have ha : 0 < baseA k := Real.exp_pos _
  have hlt := (lt_div_iff₀ ha).mp (hlog.trans_le hl)
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ((mul_pos hK ha).trans hlt)).mpr hlt)
    (diag_revenue k N h).2.2.2


end

theorem solution :
    (∀ K : ℝ, 0 < K → ∃ X Y : Measure ℝ,
      PositiveFiniteLaw X ∧ PositiveFiniteLaw Y ∧
      ENNReal.ofReal K * benchmarkSym (productLaw (oppositeLaw X Y)) < opt (productLaw (oppositeLaw X Y))) ∧
    (∀ Q : ℕ, 0 < Q → ∀ F : Marginals (Fin Q), HalfTailScope F →
      opt (productLaw F) ≤ 1094 * benchmarkSym (productLaw F)) := by
  exact ⟨separation,fun _ hQ F hF => half_result hQ F hF⟩
