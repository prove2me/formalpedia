-- Prove2me | solution 1 for CCProphetSec.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:54:04.196793+00:00
-- url     : https://prove2.me/submissions/01c1d002-75e9-4435-88d7-b4e0e24d2dd3

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral
import Definitions.hex_36.hex_ca.Def_CCProphetSec_value
import Definitions.hex_0b.hex_87.Def_CCProphetSec_expectedOpt
import Definitions.hex_74.hex_9a.Def_CCProphetSec_pTauFam
import Definitions.hex_9f.hex_b7.Def_CCProphetSec_cdfOf
import Definitions.hex_bc.hex_f5.Def_CCProphetSec_maxLaw


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

instance unif01_isProb : IsProbabilityMeasure unif01 := by
  unfold unif01; constructor; simp

lemma unif01_Iic (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : unif01 (Set.Iic θ) = ENNReal.ofReal θ := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Iic]
  rw [show Set.Iic θ ∩ Set.Icc 0 1 = Set.Icc 0 θ by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor <;> intro h <;>
      refine ⟨?_, ?_⟩ <;> try linarith [h.1, h.2]
    · exact ⟨h.1, h.2.trans h1⟩]
  simp

lemma unif01_Ioi (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : unif01 (Set.Ioi θ) = ENNReal.ofReal (1 - θ) := by
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), unif01_Iic θ h0 h1,
    measure_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]

/-- law of one coordinate `(t, V, U)` -/
noncomputable def coordLaw (G : Measure ℝ≥0) : Measure (ℝ × ℝ≥0 × ℝ) := unif01.prod (G.prod unif01)

instance coordLaw_isProb (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (coordLaw G) := by
  unfold coordLaw; infer_instance

lemma inputLaw_eq (n k : ℕ) (F : Fin n → Measure ℝ≥0) :
    inputLaw n k F = Measure.pi fun e : Fin n × Fin k => coordLaw (F e.1) := rfl

lemma inputLaw_isProb (n k : ℕ) (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i)) :
    IsProbabilityMeasure (inputLaw n k F) := by
  rw [inputLaw_eq]; infer_instance

lemma inputLaw_box (n k : ℕ) (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (S : Fin n × Fin k → Set (ℝ × ℝ≥0 × ℝ)) :
    inputLaw n k F (Set.univ.pi S) = ∏ e, coordLaw (F e.1) (S e) := by
  rw [inputLaw_eq]; exact Measure.pi_pi _ _

/-- reward is zero when every accepted reward has value zero -/
lemma reward_eq_zero {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ)
    (h : ∀ e, D e x = true → (x e).2.1 = 0) : reward D x = 0 := by
  classical
  unfold reward
  apply le_antisymm _ zero_le
  apply Finset.sup_le
  intro e he
  simp only [Finset.mem_filter] at he
  exact (h e he.2.1).le

lemma reward_le {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (c : ℝ≥0)
    (h : ∀ e, (x e).2.1 ≤ c) : reward D x ≤ c := by
  classical
  unfold reward
  exact Finset.sup_le fun e _ => h e

lemma stopTime_le {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (e : Fin n × Fin k)
    (he : D e x = true) : stopTime D x ≤ (x e).1 := by
  classical
  unfold stopTime
  have hne : (Finset.univ.filter fun e => D e x = true).Nonempty := ⟨e, by simp [he]⟩
  rw [dif_pos hne]
  exact Finset.inf'_le _ (by simp [he])

lemma le_stopTime {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (e : Fin n × Fin k)
    (he : D e x = true) : ∃ e', D e' x = true ∧ (x e').1 = stopTime D x := by
  classical
  unfold stopTime
  have hne : (Finset.univ.filter fun e => D e x = true).Nonempty := ⟨e, by simp [he]⟩
  rw [dif_pos hne]
  obtain ⟨e', he', h⟩ := Finset.exists_mem_eq_inf' hne fun e => (x e).1
  exact ⟨e', by simpa using he', h.symm⟩

/-- if some reward is accepted and all accepted rewards at the stopping time have value `v`,
the reward is `v` -/
lemma reward_eq_of {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (v : ℝ≥0)
    (e0 : Fin n × Fin k) (he0 : D e0 x = true)
    (h : ∀ e, D e x = true → (x e).1 = stopTime D x → (x e).2.1 = v) : reward D x = v := by
  classical
  obtain ⟨e', he', ht⟩ := le_stopTime D x e0 he0
  unfold reward
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact (h e he.1 he.2).le
  · rw [← h e' he' ht]
    exact Finset.le_sup (f := fun e => (x e).2.1) (by simp [he', ht])

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

lemma measurable_finset_sup {ι X : Type*} [MeasurableSpace X] (s : Finset ι) (f : ι → X → ℝ≥0)
    (hf : ∀ i, Measurable (f i)) : Measurable fun x => s.sup fun i => f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (hf a).sup ih

lemma measurable_finset_inf' {ι X : Type*} [MeasurableSpace X] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) : Measurable fun x => s.inf' hs fun i => f i x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s ha hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf a).inf ih

/-- stopping time with a fixed acceptance pattern -/
noncomputable def stopPat {n k : ℕ} (b : Fin n × Fin k → Bool) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) : ℝ :=
  if h : (Finset.univ.filter fun e => b e = true).Nonempty then
    (Finset.univ.filter fun e => b e = true).inf' h fun e => (x e).1
  else 1

noncomputable def rewardPat {n k : ℕ} (b : Fin n × Fin k → Bool) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :
    ℝ≥0 :=
  Finset.univ.sup fun e => if b e = true ∧ (x e).1 = stopPat b x then (x e).2.1 else 0

lemma measurable_stopPat {n k : ℕ} (b : Fin n × Fin k → Bool) : Measurable (stopPat (n := n) (k := k) b) := by
  unfold stopPat
  split_ifs with h
  · exact measurable_finset_inf' _ h _ fun e => (measurable_pi_apply e).fst
  · exact measurable_const

lemma measurable_rewardPat {n k : ℕ} (b : Fin n × Fin k → Bool) :
    Measurable (rewardPat (n := n) (k := k) b) := by
  unfold rewardPat
  apply measurable_finset_sup
  intro e
  by_cases hb : b e = true
  · simp only [hb, true_and]
    refine Measurable.ite ?_ ((measurable_pi_apply e).snd.fst) measurable_const
    exact measurableSet_eq_fun (measurable_pi_apply e).fst (measurable_stopPat b)
  · simp [hb]

lemma reward_eq_rewardPat {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :
    reward D x = rewardPat (fun e => D e x) x := by
  classical
  have hst : stopTime D x = stopPat (fun e => D e x) x := rfl
  unfold reward rewardPat
  rw [← hst]
  apply le_antisymm
  · apply Finset.sup_le; intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact le_trans (by simp [he]) (Finset.le_sup (f := fun e =>
      if D e x = true ∧ (x e).1 = stopTime D x then (x e).2.1 else 0) (Finset.mem_univ e))
  · apply Finset.sup_le; intro e _
    split_ifs with h
    · exact Finset.le_sup (f := fun e => (x e).2.1) (by simp [h])
    · exact zero_le

lemma measurable_reward {n k : ℕ} (D : Rule n k) (hD : ∀ e, Measurable (D e)) :
    Measurable (reward D) := by
  classical
  have : reward D = fun x => ∑ b : Fin n × Fin k → Bool,
      if (fun e => D e x) = b then rewardPat b x else 0 := by
    funext x
    rw [Finset.sum_ite_eq (Finset.univ) (fun e => D e x) (fun b => rewardPat b x)]
    simp [reward_eq_rewardPat]
  rw [this]
  apply Finset.measurable_sum
  intro b _
  refine Measurable.ite ?_ (measurable_rewardPat b) measurable_const
  have : {x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ | (fun e => D e x) = b} = ⋂ e, {x | D e x = b e} := by
    ext x; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun e => hD e (measurableSet_singleton _)

/-- if some reward is accepted before `s`, and every reward accepted before `s` exceeds `v`,
the reward exceeds `v` -/
lemma lt_reward_of {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (v : ℝ) (s : ℝ)
    (h0 : ∃ e, D e x = true ∧ (x e).1 < s)
    (h : ∀ e, D e x = true → (x e).1 < s → v < (x e).2.1) : v < (reward D x : ℝ) := by
  classical
  obtain ⟨e, he, hs⟩ := h0
  obtain ⟨e', he', ht⟩ := le_stopTime D x e he
  have hle := stopTime_le D x e he
  have h1 : v < (x e').2.1 := h e' he' (by linarith)
  have : (x e').2.1 ≤ reward D x := by
    unfold reward
    exact Finset.le_sup (f := fun e => (x e).2.1) (by simp [he', ht])
  exact lt_of_lt_of_le h1 (by exact_mod_cast this)

/-- if `e` is accepted and every other accepted reward arrives strictly later, the reward is
`V_e` -/
lemma reward_eq_first {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ)
    (e : Fin n × Fin k) (he : D e x = true)
    (h : ∀ e', e' ≠ e → D e' x = true → (x e).1 < (x e').1) : reward D x = (x e).2.1 := by
  apply reward_eq_of D x _ e he
  intro e' he' ht
  by_cases hee : e' = e
  · rw [hee]
  · exfalso
    have h1 := h e' hee he'
    have h2 := stopTime_le D x e he
    linarith

lemma measurable_opt {n : ℕ} : Measurable fun w : Fin n → ℝ≥0 => Finset.univ.sup w := by
  have := measurable_finset_sup (X := Fin n → ℝ≥0) Finset.univ (fun i w => w i)
    (fun i => measurable_pi_apply i)
  simpa using this

/-- layer-cake reduction: tail domination implies value domination -/
lemma value_ge_of_tail {n k : ℕ} (F : Fin n → Measure ℝ≥0) (D : Rule n k)
    (hD : ∀ e, Measurable (D e)) (c : ℝ)
    (h : ∀ v : ℝ, 0 < v → ENNReal.ofReal c * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤
      inputLaw n k F {x | v < (reward D x : ℝ)}) :
    ENNReal.ofReal c * expectedOpt F ≤ value n k F D := by
  unfold expectedOpt value
  have e1 : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0), Measurable f →
      ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ t in Set.Ioi 0, μ {x | t < (f x : ℝ)} := by
    intro X _ μ f hf
    have := lintegral_eq_lintegral_meas_lt μ (f := fun x => ((f x : ℝ≥0) : ℝ))
      (Filter.Eventually.of_forall fun x => (f x).2) hf.coe_nnreal_real.aemeasurable
    simp only [ENNReal.ofReal_coe_nnreal] at this
    exact this
  rw [e1 _ _ _ measurable_opt, e1 _ _ _ (measurable_reward D hD)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact h t ht

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- the CDF of the maximum of two independent samples is the product of the CDFs -/
lemma cdf_max2 (F₁ F₂ : Measure ℝ≥0) [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    (x : ℝ≥0) : cdfOf (maxLaw ![F₁, F₂]) x = cdfOf F₁ x * cdfOf F₂ x := by
  unfold cdfOf maxLaw
  rw [Measure.map_apply measurable_opt measurableSet_Iic]
  have hpre : (fun v : Fin 2 → ℝ≥0 => Finset.univ.sup v) ⁻¹' Set.Iic x =
      Set.univ.pi fun _ => Set.Iic x := by
    ext v; simp [Finset.sup_le_iff, Fin.forall_fin_two, Pi.le_def]
  have hP : ∀ i, IsProbabilityMeasure (![F₁, F₂] i) := fun i => by
    fin_cases i <;> simp <;> infer_instance
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  simp

lemma cdfOf_mem (F : Measure ℝ≥0) [IsProbabilityMeasure F] (x : ℝ≥0) :
    0 ≤ cdfOf F x ∧ cdfOf F x ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩

lemma cdfOf_mono (F : Measure ℝ≥0) [IsProbabilityMeasure F] : Monotone (cdfOf F) := by
  intro x y h
  unfold cdfOf
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr h))

/-- Chebyshev's integral inequality for similarly ordered bounded functions on `[0, t]`, `t ≤ 1` -/
lemma cheb_comon (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℝ → ℝ) (ha : Measurable a)
    (hb : Measurable b) (ha0 : ∀ s, 0 ≤ a s) (ha1 : ∀ s, a s ≤ 1) (hb0 : ∀ s, 0 ≤ b s)
    (hb1 : ∀ s, b s ≤ 1) (hcom : ∀ s s', 0 ≤ (a s - a s') * (b s - b s')) :
    (∫ s in Set.Ioc 0 t, a s) * (∫ s in Set.Ioc 0 t, b s) ≤ ∫ s in Set.Ioc 0 t, a s * b s := by
  set μ := volume.restrict (Set.Ioc (0:ℝ) t) with hμ
  have : IsFiniteMeasure μ := by
    rw [hμ]; exact isFiniteMeasure_restrict.mpr (by simp)
  have hint : ∀ f : ℝ → ℝ, Measurable f → (∀ s, 0 ≤ f s) → (∀ s, f s ≤ 1) → Integrable f μ := by
    intro f hf h0 h1
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]; exact h1 s
  have hIa := hint a ha ha0 ha1
  have hIb := hint b hb hb0 hb1
  have hIab := hint (fun s => a s * b s) (ha.mul hb) (fun s => mul_nonneg (ha0 s) (hb0 s))
    (fun s => by nlinarith [ha0 s, ha1 s, hb0 s, hb1 s])
  have hI1 := hint (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have hT : ∫ _s, (1:ℝ) ∂μ = t := by
    rw [integral_const, smul_eq_mul, mul_one, hμ, measureReal_restrict_apply_univ]
    simp [ht0]
  have hnonneg : 0 ≤ ∫ z, (a z.1 - a z.2) * (b z.1 - b z.2) ∂(μ.prod μ) :=
    integral_nonneg fun z => hcom z.1 z.2
  have hexp : (fun z : ℝ × ℝ => (a z.1 - a z.2) * (b z.1 - b z.2)) = fun z =>
      ((a z.1 * b z.1) * 1 + 1 * (a z.2 * b z.2)) - (a z.1 * b z.2 + b z.1 * a z.2) := by
    funext z; ring
  have h1 : Integrable (fun z : ℝ × ℝ => a z.1 * b z.1 * 1) (μ.prod μ) := hIab.mul_prod hI1
  have h2 : Integrable (fun z : ℝ × ℝ => 1 * (a z.2 * b z.2)) (μ.prod μ) := hI1.mul_prod hIab
  have h3 : Integrable (fun z : ℝ × ℝ => a z.1 * b z.2) (μ.prod μ) := hIa.mul_prod hIb
  have h4 : Integrable (fun z : ℝ × ℝ => b z.1 * a z.2) (μ.prod μ) := hIb.mul_prod hIa
  have h12 : Integrable (fun z : ℝ × ℝ => a z.1 * b z.1 * 1 + 1 * (a z.2 * b z.2)) (μ.prod μ) :=
    h1.add h2
  have h34 : Integrable (fun z : ℝ × ℝ => a z.1 * b z.2 + b z.1 * a z.2) (μ.prod μ) := h3.add h4
  rw [hexp, integral_sub h12 h34, integral_add h1 h2, integral_add h3 h4] at hnonneg
  rw [integral_prod_mul (fun s => a s * b s) (fun _ => (1:ℝ)),
    integral_prod_mul (fun _ => (1:ℝ)) (fun s => a s * b s),
    integral_prod_mul a b, integral_prod_mul b a, hT] at hnonneg
  have hab0 : 0 ≤ ∫ s, a s * b s ∂μ := integral_nonneg fun s => mul_nonneg (ha0 s) (hb0 s)
  nlinarith

lemma integrable_unit (t : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (h0 : ∀ s, 0 ≤ f s)
    (h1 : ∀ s, f s ≤ 1) : Integrable f (volume.restrict (Set.Ioc (0:ℝ) t)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) t)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]; exact h1 s

/-- **Lemma 2.1** of Ezra–Garbuz: `p_τ(t, F₁·F₂) ≤ p_τ(t, F₁, F₂)` -/
theorem lemma21_main (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (F₁ F₂ : Measure ℝ≥0)
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTau τ t (cdfOf (maxLaw ![F₁, F₂])) ≤ pTauFam τ t ![cdfOf F₁, cdfOf F₂] := by
  set a : ℝ → ℝ := fun s => 1 - cdfOf F₁ (τ s) with ha
  set b : ℝ → ℝ := fun s => 1 - cdfOf F₂ (τ s) with hb
  have ham : Measurable a := measurable_const.sub ((cdfOf_mono F₁).measurable.comp hτ)
  have hbm : Measurable b := measurable_const.sub ((cdfOf_mono F₂).measurable.comp hτ)
  have ha0 : ∀ s, 0 ≤ a s := fun s => by simp only [ha]; linarith [(cdfOf_mem F₁ (τ s)).2]
  have ha1 : ∀ s, a s ≤ 1 := fun s => by simp only [ha]; linarith [(cdfOf_mem F₁ (τ s)).1]
  have hb0 : ∀ s, 0 ≤ b s := fun s => by simp only [hb]; linarith [(cdfOf_mem F₂ (τ s)).2]
  have hb1 : ∀ s, b s ≤ 1 := fun s => by simp only [hb]; linarith [(cdfOf_mem F₂ (τ s)).1]
  have hcom : ∀ s s', 0 ≤ (a s - a s') * (b s - b s') := by
    intro s s'
    simp only [ha, hb]
    rcases le_total (τ s) (τ s') with h | h
    · have h1 := cdfOf_mono F₁ h; have h2 := cdfOf_mono F₂ h; nlinarith
    · have h1 := cdfOf_mono F₁ h; have h2 := cdfOf_mono F₂ h; nlinarith
  have hcheb := cheb_comon t ht.1 ht.2 a b ham hbm ha0 ha1 hb0 hb1 hcom
  have hIa := integrable_unit t a ham ha0 ha1
  have hIb := integrable_unit t b hbm hb0 hb1
  have hIab := integrable_unit t (fun s => a s * b s) (ham.mul hbm)
    (fun s => mul_nonneg (ha0 s) (hb0 s)) (fun s => by nlinarith [ha0 s, ha1 s, hb0 s, hb1 s])
  have hL : pTau τ t (cdfOf (maxLaw ![F₁, F₂])) =
      (∫ s in Set.Ioc 0 t, a s) + (∫ s in Set.Ioc 0 t, b s) - ∫ s in Set.Ioc 0 t, a s * b s := by
    unfold pTau
    have hIapb : Integrable (fun s => a s + b s) (volume.restrict (Set.Ioc (0:ℝ) t)) := hIa.add hIb
    rw [intervalIntegral.integral_of_le ht.1, ← integral_add hIa hIb, ← integral_sub hIapb hIab]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [cdf_max2, ha, hb, Pi.add_apply, Pi.sub_apply]
    ring
  have hR : pTauFam τ t ![cdfOf F₁, cdfOf F₂] =
      1 - (1 - ∫ s in Set.Ioc 0 t, a s) * (1 - ∫ s in Set.Ioc 0 t, b s) := by
    unfold pTauFam pTau
    rw [Fin.prod_univ_two, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    simp [ha, hb]
  rw [hL, hR]
  nlinarith

end CCProphetSec


open CCProphetSec in
theorem solution (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (F₁ F₂ : MeasureTheory.Measure ℝ≥0)
    [MeasureTheory.IsProbabilityMeasure F₁] [MeasureTheory.IsProbabilityMeasure F₂] (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTau τ t (cdfOf (maxLaw ![F₁, F₂])) ≤ pTauFam τ t ![cdfOf F₁, cdfOf F₂] :=
  lemma21_main τ hτ F₁ F₂ t ht

