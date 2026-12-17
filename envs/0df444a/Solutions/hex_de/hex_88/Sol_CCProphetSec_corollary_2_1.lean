-- Prove2me | solution 1 for CCProphetSec.corollary_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:18.533165+00:00
-- url     : https://prove2.me/submissions/cfbb9350-1dfd-4d68-950b-0716ee2bd985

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



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- Cauchy–Schwarz on `[0, t]` for bounded functions -/
lemma cs_unit (t : ℝ) (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s, f s ≤ 1) (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) :
    (∫ s in Set.Ioc 0 t, f s * g s) ^ 2 ≤
      (∫ s in Set.Ioc 0 t, f s ^ 2) * (∫ s in Set.Ioc 0 t, g s ^ 2) := by
  set μ := volume.restrict (Set.Ioc (0:ℝ) t) with hμ
  have hF := integrable_unit t (fun s => f s ^ 2) (hf.pow_const 2) (fun s => sq_nonneg _)
    (fun s => by nlinarith [hf0 s, hf1 s])
  have hG := integrable_unit t (fun s => g s ^ 2) (hg.pow_const 2) (fun s => sq_nonneg _)
    (fun s => by nlinarith [hg0 s, hg1 s])
  have hH := integrable_unit t (fun s => f s * g s) (hf.mul hg) (fun s => mul_nonneg (hf0 s) (hg0 s))
    (fun s => by nlinarith [hf0 s, hf1 s, hg0 s, hg1 s])
  have hnonneg : 0 ≤ ∫ z, (f z.1 * g z.2 - f z.2 * g z.1) ^ 2 ∂(μ.prod μ) :=
    integral_nonneg fun z => sq_nonneg _
  have hexp : (fun z : ℝ × ℝ => (f z.1 * g z.2 - f z.2 * g z.1) ^ 2) = fun z =>
      (f z.1 ^ 2 * g z.2 ^ 2 + g z.1 ^ 2 * f z.2 ^ 2) - 2 * ((f z.1 * g z.1) * (f z.2 * g z.2)) := by
    funext z; ring
  have h1 : Integrable (fun z : ℝ × ℝ => f z.1 ^ 2 * g z.2 ^ 2) (μ.prod μ) := hF.mul_prod hG
  have h2 : Integrable (fun z : ℝ × ℝ => g z.1 ^ 2 * f z.2 ^ 2) (μ.prod μ) := hG.mul_prod hF
  have h3 : Integrable (fun z : ℝ × ℝ => (f z.1 * g z.1) * (f z.2 * g z.2)) (μ.prod μ) :=
    hH.mul_prod hH
  have h12 : Integrable (fun z : ℝ × ℝ => f z.1 ^ 2 * g z.2 ^ 2 + g z.1 ^ 2 * f z.2 ^ 2) (μ.prod μ) :=
    h1.add h2
  have h3' : Integrable (fun z : ℝ × ℝ => 2 * ((f z.1 * g z.1) * (f z.2 * g z.2))) (μ.prod μ) :=
    h3.const_mul 2
  rw [hexp, integral_sub h12 h3', integral_add h1 h2, integral_const_mul] at hnonneg
  rw [integral_prod_mul (fun s => f s ^ 2) (fun s => g s ^ 2),
    integral_prod_mul (fun s => g s ^ 2) (fun s => f s ^ 2),
    integral_prod_mul (fun s => f s * g s) (fun s => f s * g s)] at hnonneg
  nlinarith

/-- **Lemma 2.2** of Ezra–Garbuz: `p_τ(t, F₁, F₂) ≤ p_τ(t, √(F₁F₂), √(F₁F₂))` -/
theorem lemma22_main (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (F₁ F₂ : Measure ℝ≥0)
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTauFam τ t ![cdfOf F₁, cdfOf F₂] ≤
      pTauFam τ t ![fun x => Real.sqrt (cdfOf (maxLaw ![F₁, F₂]) x),
        fun x => Real.sqrt (cdfOf (maxLaw ![F₁, F₂]) x)] := by
  set g1 : ℝ → ℝ := fun s => cdfOf F₁ (τ s) with hg1
  set g2 : ℝ → ℝ := fun s => cdfOf F₂ (τ s) with hg2
  set f : ℝ → ℝ := fun s => Real.sqrt (g1 s) with hf
  set g : ℝ → ℝ := fun s => Real.sqrt (g2 s) with hg
  have hg1m : Measurable g1 := (cdfOf_mono F₁).measurable.comp hτ
  have hg2m : Measurable g2 := (cdfOf_mono F₂).measurable.comp hτ
  have hfm : Measurable f := hg1m.sqrt
  have hgm : Measurable g := hg2m.sqrt
  have hg10 : ∀ s, 0 ≤ g1 s := fun s => (cdfOf_mem F₁ _).1
  have hg11 : ∀ s, g1 s ≤ 1 := fun s => (cdfOf_mem F₁ _).2
  have hg20 : ∀ s, 0 ≤ g2 s := fun s => (cdfOf_mem F₂ _).1
  have hg21 : ∀ s, g2 s ≤ 1 := fun s => (cdfOf_mem F₂ _).2
  have hf0 : ∀ s, 0 ≤ f s := fun s => Real.sqrt_nonneg _
  have hf1 : ∀ s, f s ≤ 1 := fun s => Real.sqrt_le_one.mpr (hg11 s)
  have hg0 : ∀ s, 0 ≤ g s := fun s => Real.sqrt_nonneg _
  have hgg1 : ∀ s, g s ≤ 1 := fun s => Real.sqrt_le_one.mpr (hg21 s)
  have hfsq : ∀ s, f s ^ 2 = g1 s := fun s => Real.sq_sqrt (hg10 s)
  have hgsq : ∀ s, g s ^ 2 = g2 s := fun s => Real.sq_sqrt (hg20 s)
  have hcs := cs_unit t f g hfm hgm hf0 hf1 hg0 hgg1
  simp only [hfsq, hgsq] at hcs
  set Y := ∫ s in Set.Ioc 0 t, g1 s
  set Z := ∫ s in Set.Ioc 0 t, g2 s
  set X := ∫ s in Set.Ioc 0 t, f s * g s
  have hI := fun (h : ℝ → ℝ) hm h0 h1 => integrable_unit t h hm h0 h1
  have hI1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Set.Ioc (0:ℝ) t)) :=
    hI _ measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have hT : ∫ _s in Set.Ioc 0 t, (1:ℝ) = t := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]; simp [ht.1]
  have hY := hI g1 hg1m hg10 hg11
  have hZ := hI g2 hg2m hg20 hg21
  have hXI := hI (fun s => f s * g s) (hfm.mul hgm) (fun s => mul_nonneg (hf0 s) (hg0 s))
    (fun s => by nlinarith [hf0 s, hf1 s, hg0 s, hgg1 s])
  -- AM-GM: `2X ≤ Y + Z`
  have hX2 : 2 * X ≤ Y + Z := by
    have : ∀ s, 2 * (f s * g s) ≤ g1 s + g2 s := fun s => by
      rw [← hfsq, ← hgsq]; nlinarith [sq_nonneg (f s - g s)]
    have hYZ : Integrable (fun s => g1 s + g2 s) (volume.restrict (Set.Ioc (0:ℝ) t)) := hY.add hZ
    have := integral_mono (hXI.const_mul 2) hYZ this
    rw [integral_const_mul, integral_add hY hZ] at this
    exact this
  have hX0 : 0 ≤ X := integral_nonneg fun s => mul_nonneg (hf0 s) (hg0 s)
  have hY0 : 0 ≤ Y := integral_nonneg hg10
  have hZ0 : 0 ≤ Z := integral_nonneg hg20
  have hpt : ∀ (G : ℝ≥0 → ℝ) (hG : Integrable (fun s => G (τ s)) (volume.restrict (Set.Ioc (0:ℝ) t))),
      pTau τ t G = t - ∫ s in Set.Ioc 0 t, G (τ s) := by
    intro G hG
    unfold pTau
    rw [intervalIntegral.integral_of_le ht.1, integral_sub hI1 hG, hT]
  have hsq : ∀ s, Real.sqrt (cdfOf (maxLaw ![F₁, F₂]) (τ s)) = f s * g s := by
    intro s; rw [cdf_max2, Real.sqrt_mul (hg10 s)]
  have hXI' : Integrable (fun s => Real.sqrt (cdfOf (maxLaw ![F₁, F₂]) (τ s)))
      (volume.restrict (Set.Ioc (0:ℝ) t)) := by
    simp_rw [hsq]; exact hXI
  have hXeq : ∫ s in Set.Ioc 0 t, Real.sqrt (cdfOf (maxLaw ![F₁, F₂]) (τ s)) = X := by
    simp_rw [hsq]; rfl
  unfold pTauFam
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hpt _ hY, hpt _ hZ, hpt _ hXI', hXeq]
  have ht1 := ht.2
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hX0]

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

lemma cdf_maxN {n : ℕ} (F : Fin n → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (F i)] (x : ℝ≥0) :
    cdfOf (maxLaw F) x = ∏ i, cdfOf (F i) x := by
  unfold cdfOf maxLaw
  rw [Measure.map_apply measurable_opt measurableSet_Iic]
  have hpre : (fun v : Fin n → ℝ≥0 => Finset.univ.sup v) ⁻¹' Set.Iic x =
      Set.univ.pi fun _ => Set.Iic x := by
    ext v; simp [Finset.sup_le_iff, Pi.le_def]
  rw [hpre, Measure.pi_pi, ENNReal.toReal_prod]

lemma pTau_eq (τ : ℝ → ℝ≥0) (t : ℝ) (ht0 : 0 ≤ t) (G : ℝ≥0 → ℝ)
    (hG : Integrable (fun s => G (τ s)) (volume.restrict (Set.Ioc (0:ℝ) t))) :
    pTau τ t G = t - ∫ s in Set.Ioc 0 t, G (τ s) := by
  have hI1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Set.Ioc (0:ℝ) t)) :=
    integrable_unit t _ measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have hT : ∫ _s in Set.Ioc 0 t, (1:ℝ) = t := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]; simp [ht0]
  unfold pTau
  rw [intervalIntegral.integral_of_le ht0, integral_sub hI1 hG, hT]

/-- the lower integral against `(1-t)δ_{-1} + λ|_{(0,t]}` of a `[0,1]`-valued function that is `1`
at `-1` -/
lemma lint_nu (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : ℝ → ℝ) (hg : Measurable g)
    (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) :
    ∫⁻ s, ENNReal.ofReal (if s ∈ Set.Ioc 0 t then g s else 1)
        ∂(ENNReal.ofReal (1 - t) • Measure.dirac (-1 : ℝ) + volume.restrict (Set.Ioc (0:ℝ) t)) =
      ENNReal.ofReal (1 - t + ∫ s in Set.Ioc 0 t, g s) := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (if s ∈ Set.Ioc 0 t then g s else 1) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioc hg measurable_const)
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hm]
  have hnot : (-1 : ℝ) ∉ Set.Ioc 0 t := by simp
  rw [if_neg hnot, ENNReal.ofReal_one, smul_eq_mul, mul_one]
  have hI := integrable_unit t g hg hg0 hg1
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun s => ENNReal.ofReal (g s))
      (fun s hs => by simp only [if_pos hs]),
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hg0),
    ← ENNReal.ofReal_add (by linarith) (integral_nonneg hg0)]

/-- **Corollary 2.1** of Ezra–Garbuz: `p_τ(t, F_1, …, F_n) ≤ p_τ(t, ⁿ√(F_1⋯F_n), …)` -/
theorem cor21_main (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (n : ℕ) (hn : 1 ≤ n)
    (F : Fin n → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (F i)] (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTauFam τ t (fun i => cdfOf (F i)) ≤
      pTauFam τ t (fun _ : Fin n => fun x => (cdfOf (maxLaw F) x) ^ ((1 : ℝ) / n)) := by
  obtain ⟨ht0, ht1⟩ := ht
  set g : Fin n → ℝ → ℝ := fun i s => cdfOf (F i) (τ s) with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i => (cdfOf_mono (F i)).measurable.comp hτ
  have hg0 : ∀ i s, 0 ≤ g i s := fun i s => (cdfOf_mem (F i) _).1
  have hg1 : ∀ i s, g i s ≤ 1 := fun i s => (cdfOf_mem (F i) _).2
  set p : ℝ := (1:ℝ) / n with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hpdef, div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
  set H : ℝ → ℝ := fun s => (cdfOf (maxLaw F) (τ s)) ^ p with hHdef
  have hHeq : ∀ s, H s = (∏ i, g i s) ^ p := fun s => by simp only [hHdef, cdf_maxN, hgdef]
  have hHm : Measurable H := by
    have : H = fun s => (∏ i, g i s) ^ p := funext hHeq
    rw [this]; exact (Finset.measurable_prod _ fun i _ => hgm i).pow_const p
  have hP0 : ∀ s, 0 ≤ ∏ i, g i s := fun s => Finset.prod_nonneg fun i _ => hg0 i s
  have hP1 : ∀ s, ∏ i, g i s ≤ 1 := fun s => Finset.prod_le_one (fun i _ => hg0 i s) fun i _ => hg1 i s
  have hH0 : ∀ s, 0 ≤ H s := fun s => by rw [hHeq]; exact Real.rpow_nonneg (hP0 s) _
  have hH1 : ∀ s, H s ≤ 1 := fun s => by rw [hHeq]; exact Real.rpow_le_one (hP0 s) (hP1 s) hp0
  set ν : Measure ℝ := ENNReal.ofReal (1 - t) • Measure.dirac (-1 : ℝ) + volume.restrict (Set.Ioc (0:ℝ) t)
  set k : Fin n → ℝ → ℝ := fun i s => if s ∈ Set.Ioc 0 t then g i s else 1 with hkdef
  have hk0 : ∀ i s, 0 ≤ k i s := fun i s => by simp only [hkdef]; split_ifs <;> simp [hg0]
  have hkm : ∀ i, Measurable (k i) := fun i => Measurable.ite measurableSet_Ioc (hgm i) measurable_const
  have hold := ENNReal.lintegral_prod_norm_pow_le (μ := ν) Finset.univ
    (f := fun i s => ENNReal.ofReal (k i s))
    (fun i _ => (ENNReal.measurable_ofReal.comp (hkm i)).aemeasurable) (p := fun _ => p)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpdef]
        field_simp)
    (fun _ _ => hp0)
  -- left side of Hölder
  have hL : ∀ s, ∏ i, ENNReal.ofReal (k i s) ^ p =
      ENNReal.ofReal (if s ∈ Set.Ioc 0 t then H s else 1) := by
    intro s
    rw [Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_nonneg (hk0 i s) hp0,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hk0 i s) _),
      Real.finsetProd_rpow _ _ (fun i _ => hk0 i s)]
    congr 1
    by_cases hs : s ∈ Set.Ioc 0 t
    · simp only [hkdef, if_pos hs, hHeq]
    · simp only [hkdef, if_neg hs, Finset.prod_const_one, Real.one_rpow]
  simp_rw [hL] at hold
  rw [lint_nu t ht0 ht1 H hHm hH0 hH1] at hold
  have hK : ∀ i, ∫⁻ a, ENNReal.ofReal (k i a) ∂ν =
      ENNReal.ofReal (1 - t + ∫ s in Set.Ioc 0 t, g i s) :=
    fun i => lint_nu t ht0 ht1 (g i) (hgm i) (hg0 i) (hg1 i)
  simp_rw [hK] at hold
  have hIg0 : ∀ i, 0 ≤ ∫ s in Set.Ioc 0 t, g i s := fun i => integral_nonneg fun s => hg0 i s
  have hIH0 : 0 ≤ ∫ s in Set.Ioc 0 t, H s := integral_nonneg fun s => hH0 s
  rw [Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_nonneg
      (by linarith [hIg0 i]) hp0,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg
      (by linarith [hIg0 i]) _)] at hold
  have hc0 : ∀ i, 0 ≤ 1 - t + ∫ s in Set.Ioc 0 t, g i s := fun i => by
    linarith [hIg0 i]
  have hd0 : 0 ≤ 1 - t + ∫ s in Set.Ioc 0 t, H s := by
    linarith [hIH0]
  rw [ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hc0 i) _)] at hold
  rw [Real.finsetProd_rpow _ _ (fun i _ => hc0 i)] at hold
  have hpow : (1 - t + ∫ s in Set.Ioc 0 t, H s) ^ n ≤ ∏ i, (1 - t + ∫ s in Set.Ioc 0 t, g i s) := by
    have := pow_le_pow_left₀ hd0 hold n
    have e : ((∏ i, (1 - t + ∫ s in Set.Ioc 0 t, g i s)) ^ p) ^ n =
        ∏ i, (1 - t + ∫ s in Set.Ioc 0 t, g i s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i _ => hc0 i), hpdef,
        one_div, inv_mul_cancel₀ (Nat.cast_pos.mpr (by omega)).ne', Real.rpow_one]
    rwa [e] at this
  unfold pTauFam
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hIg : ∀ i, Integrable (fun s => cdfOf (F i) (τ s)) (volume.restrict (Set.Ioc (0:ℝ) t)) :=
    fun i => integrable_unit t _ (hgm i) (hg0 i) (hg1 i)
  have hIH : Integrable (fun s => (fun x => (cdfOf (maxLaw F) x) ^ p) (τ s))
      (volume.restrict (Set.Ioc (0:ℝ) t)) := integrable_unit t H hHm hH0 hH1
  rw [pTau_eq τ t ht0 _ hIH]
  simp_rw [pTau_eq τ t ht0 _ (hIg _)]
  have e1 : (1 - (t - ∫ s in Set.Ioc 0 t, (fun x => cdfOf (maxLaw F) x ^ p) (τ s))) =
      1 - t + ∫ s in Set.Ioc 0 t, H s := by simp only [hHdef]; ring
  rw [e1]
  have e2 : ∀ i, (1 - (t - ∫ s in Set.Ioc 0 t, cdfOf (F i) (τ s))) =
      1 - t + ∫ s in Set.Ioc 0 t, g i s := fun i => by simp only [hgdef]; ring
  simp_rw [e2]
  linarith

end CCProphetSec


open CCProphetSec in
theorem solution (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (n : ℕ) (hn : 1 ≤ n)
    (F : Fin n → MeasureTheory.Measure ℝ≥0) [∀ i, MeasureTheory.IsProbabilityMeasure (F i)] (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTauFam τ t (fun i => cdfOf (F i)) ≤
      pTauFam τ t (fun _ : Fin n => fun x => (cdfOf (maxLaw F) x) ^ ((1 : ℝ) / n)) :=
  cor21_main τ hτ n hn F t ht

