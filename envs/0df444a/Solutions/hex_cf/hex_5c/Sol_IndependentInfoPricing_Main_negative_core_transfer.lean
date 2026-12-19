-- Prove2me | solution 1 for IndependentInfoPricing.Main.negative_core_transfer
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:47:18.804698+00:00
-- url     : https://prove2.me/submissions/52ecbfb9-f362-424f-809c-963f56419cc0

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main
open Filter Topology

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

private lemma menu_meas (b : Bool) {M : Menu ι} (hm : M.Nonempty) : Measurable (menuPayment b M) := by
  obtain ⟨d, hd, h⟩ := select_best b M hm
  have he : menuPayment b M = fun v => (d v).2 := funext fun v => (best_spec (h v).1 (h v).2).2
  rw [he]; exact hd.snd

private lemma probability_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L : Set ℝ} (hl : D L ≠ 0) :
    IsProbabilityMeasure (conditionalLaw D L) := by
  constructor
  rw [conditionalLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hl (measure_ne_top D L)]

private lemma reflect_prob (F : Marginals ι) (hf : ProbabilityMarginals F) :
    ProbabilityMarginals (reflectedMarginals F) := by
  intro i
  have := hf i
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private lemma reflect_law (F : Marginals ι) (hf : ProbabilityMarginals F) :
    productLaw (reflectedMarginals F) = Measure.map (fun v => -v) (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  exact (Measure.pi_map_pi (μ := F) (f := fun _ (x:ℝ) => -x) (fun i => by fun_prop)).symm

private lemma cond_scale (D : Measure ℝ) [IsProbabilityMeasure D] (A : Set ℝ) :
    D A • conditionalLaw D A = D.restrict A := by
  rw [conditionalLaw, smul_smul]
  by_cases h : D A = 0
  · rw [h,zero_mul,zero_smul,Measure.restrict_eq_zero.mpr h]
  rw [ENNReal.mul_inv_cancel h (measure_ne_top D A), one_smul]

private def post (p : ℝ) (x : ℝ) := (Set.Ici p).indicator (fun _ => ENNReal.ofReal p) x

private lemma post_meas (p : ℝ) : Measurable (post p) := measurable_const.indicator measurableSet_Ici

private def unitCost (b : Bool) (t : ℝ) (x : ℝ) : ℝ := min (max (if b then x else -x) 0) t / t

private lemma unit_mem (b : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    unitCost b t x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (le_min (le_max_right _ _) ht.le) ht.le, (div_le_one ht).mpr (min_le_right _ _)⟩

private lemma unit_int (D : Measure ℝ) [IsProbabilityMeasure D] (b : Bool) {t : ℝ} (ht : 0 < t) :
    Integrable (unitCost b t) D := by
  have hm : Measurable (unitCost b t) := by unfold unitCost; cases b <;> simp <;> fun_prop
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall
    fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (unit_mem b ht x).1]; exact (unit_mem b ht x).2)

variable [DecidableEq ι]

private def joinOrth (S : Finset ι) (x : Values S) (y : Values {i // i ∉ S}) : Values ι :=
  fun i => if h : i ∈ S then x ⟨i,h⟩ else y ⟨i,h⟩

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

private lemma law_eq (F : Marginals ι) (S : Finset ι) : orthantLaw F S = productLaw (part F S) := by
  unfold orthantLaw
  congr 1
  funext i
  by_cases h : i ∈ S
  · simp [h,part,sideSet,positiveBranch]
  · simp only [if_neg h,part,sideSet,negativeBranch]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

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

private lemma mass_orth (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι) :
    productLaw F (orthant S) = signWeight F S := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  rw [orthant_eq,productLaw,Measure.pi_pi,sign_eq]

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

private lemma lift_sum (x : ι → ℝ≥0∞) (hx : ∀ i, x i ≠ ∞) (S : Finset ι) :
    ∑ i ∈ S, x i = ENNReal.ofReal (∑ i ∈ S, (x i).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hx i)).symm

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

theorem solution {Q : ℕ} (F : Marginals (Fin Q))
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
