-- Prove2me | solution 1 for CCProphetSec.observation_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:02:00.235809+00:00
-- url     : https://prove2.me/submissions/b56f463b-ad34-4927-a0c7-7348e58075e9

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral
import Definitions.hex_36.hex_ca.Def_CCProphetSec_value
import Definitions.hex_0b.hex_87.Def_CCProphetSec_expectedOpt
import Definitions.hex_b7.hex_91.Def_CCProphetSec_IsBlind
import Definitions.hex_1d.hex_77.Def_CCProphetSec_IsSingleThreshold
import Definitions.hex_da.hex_54.Def_CCProphetSec_inputLawFix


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

/-- one-coordinate Fubini for a product of probability measures -/
lemma pi_slice {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (e : ι) (A : Set α) (hA : MeasurableSet A)
    (C : ι → Set (α × α)) (hC : ∀ i, MeasurableSet (C i)) :
    Measure.pi μ {x | x e ∈ A ∧ ∀ j, j ≠ e → (x e, x j) ∈ C j} =
      ∫⁻ y in A, ∏ j ∈ Finset.univ.erase e, μ j {z | (y, z) ∈ C j} ∂(μ e) := by
  let p : ι → Prop := fun j => j = e
  have hΦ := measurePreserving_piEquivPiSubtypeProd μ p
  set S := {x : ι → α | x e ∈ A ∧ ∀ j, j ≠ e → (x e, x j) ∈ C j} with hSdef
  have hS : MeasurableSet S := by
    have : S = (fun x : ι → α => x e) ⁻¹' A ∩ ⋂ j, {x | j ≠ e → (x e, x j) ∈ C j} := by
      ext x; simp [hSdef]
    rw [this]
    refine (measurable_pi_apply e hA).inter (MeasurableSet.iInter fun j => ?_)
    by_cases hj : j = e
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_const]
      exact ((measurable_pi_apply e).prodMk (measurable_pi_apply j)) (hC j)
  rw [← (hΦ.symm _).measure_preimage_equiv S]
  rw [Measure.prod_apply ((MeasurableEquiv.measurable _) hS)]
  set g : α → ℝ≥0∞ := fun y => ∏ j : {j // ¬ p j}, μ j {z | (y, z) ∈ C j} with hg
  have hgm : Measurable g := by
    apply Finset.measurable_prod
    intro j _
    exact measurable_measure_prodMk_left (hC j)
  have hslice : ∀ f : (∀ i : Subtype p, α),
      (Measure.pi fun i : {i // ¬ p i} => μ i)
        (Prod.mk f ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p).symm ⁻¹' S)) =
        A.indicator g (f ⟨e, rfl⟩) := by
    intro f
    by_cases hf : f ⟨e, rfl⟩ ∈ A
    · rw [Set.indicator_of_mem hf]
      have : Prod.mk f ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p).symm ⁻¹' S) =
          Set.univ.pi fun j : {j // ¬ p j} => {z | (f ⟨e, rfl⟩, z) ∈ C j} := by
        ext z
        simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hf]
        constructor
        · intro h a b
          simpa [dif_neg b] using h a b
        · intro h j hj
          simpa [dif_neg hj] using h j hj
      rw [this, Measure.pi_pi]
    · rw [Set.indicator_of_notMem hf]
      have : Prod.mk f ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p).symm ⁻¹' S) = ∅ := by
        ext z
        simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hf]
      rw [this, measure_empty]
  simp_rw [hslice]
  have hev := measurePreserving_eval (fun i : Subtype p => μ i) ⟨e, rfl⟩
  have h2 := hev.lintegral_comp (hgm.indicator hA)
  simp only [Function.eval] at h2
  trans ∫⁻ b, A.indicator g b ∂(μ e)
  · convert h2
  rw [lintegral_indicator hA]
  apply setLIntegral_congr_fun hA
  intro y _
  simp only [hg]
  rw [Finset.prod_subtype (Finset.univ.erase e) (p := fun j => ¬ p j)]
  intro j; simp [p]

end CCProphetSec

namespace CCProphetSec

/-- the rule whose decision on reward `e` depends only on `x e` -/
def localRule {n k : ℕ} (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) : Rule n k := fun e x => d e (x e)

lemma measurableSet_notBefore {n k : ℕ} (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool)
    (hd : ∀ e, Measurable (d e)) (j : Fin n × Fin k) :
    MeasurableSet {p : (ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ) | ¬ (p.2.1 ≤ p.1.1 ∧ d j p.2 = true)} := by
  have h1 : MeasurableSet {p : (ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ) | p.2.1 ≤ p.1.1} :=
    measurableSet_le (measurable_snd.fst) (measurable_fst.fst)
  have h2 : MeasurableSet {p : (ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ) | d j p.2 = true} :=
    (hd j).comp measurable_snd (measurableSet_singleton true)
  exact (h1.inter h2).compl

/-- The engine: the events "`e` is accepted with value above `v` and no other reward is accepted
before it" are disjoint, contained in `{reward > v}`, and computed by one-coordinate Fubini. -/
lemma engine {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) (hd : ∀ e, Measurable (d e)) (v : ℝ)
    (A : Fin n × Fin k → Set (ℝ × ℝ≥0 × ℝ)) (hA : ∀ e, MeasurableSet (A e))
    (hAd : ∀ e y, y ∈ A e → d e y = true ∧ v < (y.2.1 : ℝ)) :
    ∑ e, ∫⁻ y in A e, ∏ j ∈ Finset.univ.erase e,
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} ∂(coordLaw (F e.1)) ≤
      inputLaw n k F {x | v < (reward (localRule d) x : ℝ)} := by
  classical
  haveI : ∀ e : Fin n × Fin k, IsProbabilityMeasure (coordLaw (F e.1)) := fun e => by
    haveI := hF e.1; infer_instance
  set C : Fin n × Fin k → Set ((ℝ × ℝ≥0 × ℝ) × (ℝ × ℝ≥0 × ℝ)) :=
    fun j => {p | ¬ (p.2.1 ≤ p.1.1 ∧ d j p.2 = true)} with hCdef
  set E : Fin n × Fin k → Set (Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :=
    fun e => {x | x e ∈ A e ∧ ∀ j, j ≠ e → (x e, x j) ∈ C j} with hEdef
  have hEm : ∀ e, inputLaw n k F (E e) = ∫⁻ y in A e, ∏ j ∈ Finset.univ.erase e,
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} ∂(coordLaw (F e.1)) := by
    intro e
    rw [inputLaw_eq]
    exact pi_slice (fun e : Fin n × Fin k => coordLaw (F e.1)) e (A e) (hA e) C
      (fun j => measurableSet_notBefore d hd j)
  have hEmeas : ∀ e, MeasurableSet (E e) := by
    intro e
    have : E e = (fun x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ => x e) ⁻¹' A e ∩
        ⋂ j, {x | j ≠ e → (x e, x j) ∈ C j} := by
      ext x; simp [hEdef]
    rw [this]
    refine (measurable_pi_apply e (hA e)).inter (MeasurableSet.iInter fun j => ?_)
    by_cases hj : j = e
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_const]
      exact ((measurable_pi_apply e).prodMk (measurable_pi_apply j))
        (measurableSet_notBefore d hd j)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n × Fin k))) E := by
    intro e _ f _ hef
    rw [Function.onFun, Set.disjoint_left]
    intro x hxe hxf
    have h1 := hxe.2 f (Ne.symm hef)
    have h2 := hxf.2 e hef
    have hdf := (hAd f (x f) hxf.1).1
    have hde := (hAd e (x e) hxe.1).1
    simp only [hCdef, Set.mem_ofPred_eq, not_and, not_le] at h1 h2
    rcases le_total (x f).1 (x e).1 with h | h
    · have := h1 h; simp [hdf] at this
    · have := h2 h; simp [hde] at this
  have hsub : (⋃ e ∈ (Finset.univ : Finset (Fin n × Fin k)), E e) ⊆
      {x | v < (reward (localRule d) x : ℝ)} := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx
    obtain ⟨e, hxe⟩ := hx
    have hAx := hAd e (x e) hxe.1
    have hr : reward (localRule d) x = (x e).2.1 := by
      apply reward_eq_first (localRule d) x e hAx.1
      intro e' hne he'
      have := hxe.2 e' hne
      simp only [hCdef, Set.mem_ofPred_eq] at this
      unfold localRule at he'
      by_contra hc
      exact this ⟨not_lt.mp hc, he'⟩
    simp only [Set.mem_ofPred_eq, hr]
    exact hAx.2
  calc ∑ e, ∫⁻ y in A e, ∏ j ∈ Finset.univ.erase e,
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} ∂(coordLaw (F e.1))
      = ∑ e, inputLaw n k F (E e) := by simp_rw [hEm]
    _ = inputLaw n k F (⋃ e ∈ (Finset.univ : Finset (Fin n × Fin k)), E e) :=
        (measure_biUnion_finset hdisj (fun e _ => hEmeas e)).symm
    _ ≤ _ := measure_mono hsub

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

lemma unif01_Icc0 (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : unif01 (Set.Icc 0 r) = ENNReal.ofReal r := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl h1), Real.volume_Icc, sub_zero]

lemma unif01_Iio0 : unif01 (Set.Iio 0) = 0 := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio (0:ℝ) ∩ Set.Icc 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and, not_le]; intro h1 h2; linarith
  rw [this, measure_empty]

/-- probability that a coordinate arrives before `s` and is accepted, as a time integral -/
lemma coord_time_integral (G : Measure ℝ≥0) [IsProbabilityMeasure G] (d : ℝ × ℝ≥0 × ℝ → Bool)
    (hd : Measurable d) (s : ℝ) :
    coordLaw G {z | z.1 < s ∧ d z = true} =
      ∫⁻ r in Set.Iio s, (G.prod unif01) {w | d (r, w) = true} ∂unif01 := by
  unfold coordLaw
  have hm : MeasurableSet {z : ℝ × ℝ≥0 × ℝ | z.1 < s ∧ d z = true} :=
    (measurableSet_lt measurable_fst measurable_const).inter (hd (measurableSet_singleton true))
  rw [Measure.prod_apply hm, ← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr
  intro r
  by_cases hr : r < s
  · rw [Set.indicator_of_mem (by exact hr)]
    congr 1; ext w; simp [hr]
  · rw [Set.indicator_of_notMem (by exact hr)]
    have : Prod.mk r ⁻¹' {z : ℝ × ℝ≥0 × ℝ | z.1 < s ∧ d z = true} = ∅ := by
      ext w; simp [hr]
    rw [this, measure_empty]

/-- The "box" bound: if every reward accepted before time `s` has value above `v`, then
`P(reward > v) ≥ 1 - ∏_e P(e is not accepted before s)`. -/
lemma box_bound {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) (hd : ∀ e, Measurable (d e)) (v s : ℝ)
    (h : ∀ e y, y.1 < s → d e y = true → v < (y.2.1 : ℝ)) :
    1 - ∏ e, coordLaw (F e.1) {z | ¬ (z.1 < s ∧ d e z = true)} ≤
      inputLaw n k F {x | v < (reward (localRule d) x : ℝ)} := by
  classical
  haveI := inputLaw_isProb n k F hF
  set B := Set.univ.pi fun e : Fin n × Fin k => {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 < s ∧ d e z = true)}
  have hBm : MeasurableSet B := by
    apply MeasurableSet.univ_pi
    intro e
    exact ((measurableSet_lt measurable_fst measurable_const).inter
      ((hd e) (measurableSet_singleton true))).compl
  have hB : inputLaw n k F B = ∏ e, coordLaw (F e.1) {z | ¬ (z.1 < s ∧ d e z = true)} :=
    inputLaw_box n k F hF _
  rw [← hB, ← prob_compl_eq_one_sub hBm]
  apply measure_mono
  intro x hx
  simp only [B, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
    not_forall, not_not] at hx
  obtain ⟨e, he1, he2⟩ := hx
  apply lt_reward_of (localRule d) x v s ⟨e, he2, he1⟩
  intro e' h1 h2
  exact h e' (x e') h2 h1

/-- Constant-acceptance engine: if on `[0, s)` every decision `d e (r, w)` equals `d0 e w`,
then `P(reward > v) ≥ Σ_e a_e ∫_0^s ∏_j (1 - r c_j) dr`. -/
lemma engine_const {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool) (hd : ∀ e, Measurable (d e)) (v s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (d0 : Fin n × Fin k → ℝ≥0 × ℝ → Bool) (hd0 : ∀ e, Measurable (d0 e))
    (hc : ∀ e r w, r ∈ Set.Ico 0 s → d e (r, w) = d0 e w) :
    ∑ e, (F e.1).prod unif01 {w | d0 e w = true ∧ v < (w.1 : ℝ)} *
        ∫⁻ r in Set.Ico 0 s, ∏ j, (1 - ENNReal.ofReal r * (F j.1).prod unif01 {w | d0 j w = true}) ≤
      inputLaw n k F {x | v < (reward (localRule d) x : ℝ)} := by
  classical
  haveI : ∀ e : Fin n × Fin k, IsProbabilityMeasure (coordLaw (F e.1)) := fun e => by
    haveI := hF e.1; infer_instance
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  set a : Fin n × Fin k → Set (ℝ≥0 × ℝ) := fun e => {w | d0 e w = true ∧ v < (w.1 : ℝ)} with ha
  have ham : ∀ e, MeasurableSet (a e) := fun e =>
    ((hd0 e) (measurableSet_singleton true)).inter
      (measurableSet_lt measurable_const measurable_fst.coe_nnreal_real)
  set A : Fin n × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e => Set.Ico 0 s ×ˢ a e with hAdef
  have hAm : ∀ e, MeasurableSet (A e) := fun e => measurableSet_Ico.prod (ham e)
  have hAd : ∀ e y, y ∈ A e → d e y = true ∧ v < (y.2.1 : ℝ) := by
    intro e y hy
    simp only [hAdef, Set.mem_prod, ha, Set.mem_ofPred_eq] at hy
    refine ⟨?_, hy.2.2⟩
    have := hc e y.1 y.2 hy.1
    rw [show y = (y.1, y.2) from rfl, this]; exact hy.2.1
  refine le_trans ?_ (engine F hF d hd v A hAm hAd)
  apply Finset.sum_le_sum
  intro e _
  set PP : ℝ → ℝ≥0∞ := fun r => ∏ j, (1 - ENNReal.ofReal r * (F j.1).prod unif01 {w | d0 j w = true})
    with hPP
  have hPPm : Measurable PP := by
    apply Finset.measurable_prod; intro j _
    exact measurable_const.sub (ENNReal.measurable_ofReal.mul_const _)
  -- pointwise bound of the slice product
  have hpt : ∀ y ∈ A e, PP y.1 ≤ ∏ j ∈ Finset.univ.erase e,
      coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} := by
    intro y hy
    have hy1 : y.1 ∈ Set.Ico 0 s := hy.1
    have hfac : ∀ j, 1 - ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true} ≤
        coordLaw (F j.1) {z | ¬ (z.1 ≤ y.1 ∧ d j z = true)} := by
      intro j
      have hmj : MeasurableSet {z : ℝ × ℝ≥0 × ℝ | z.1 ≤ y.1 ∧ d j z = true} :=
        (measurableSet_le measurable_fst measurable_const).inter ((hd j) (measurableSet_singleton true))
      have : {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 ≤ y.1 ∧ d j z = true)} =
          {z | z.1 ≤ y.1 ∧ d j z = true}ᶜ := rfl
      rw [this, prob_compl_eq_one_sub hmj]
      refine tsub_le_tsub_left ?_ 1
      have hsub : {z : ℝ × ℝ≥0 × ℝ | z.1 ≤ y.1 ∧ d j z = true} ⊆
          (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.Icc 0 y.1 ×ˢ {w | d0 j w = true}) := by
        intro z hz
        by_cases hz0 : z.1 < 0
        · left; exact ⟨hz0, trivial⟩
        · right
          push_neg at hz0
          refine ⟨⟨hz0, hz.1⟩, ?_⟩
          have := hc j z.1 z.2 ⟨hz0, lt_of_le_of_lt hz.1 hy1.2⟩
          simp only [Set.mem_ofPred_eq]
          rw [← this]; exact hz.2
      calc coordLaw (F j.1) {z | z.1 ≤ y.1 ∧ d j z = true}
          ≤ coordLaw (F j.1) ((Set.Iio 0 ×ˢ Set.univ) ∪ (Set.Icc 0 y.1 ×ˢ {w | d0 j w = true})) :=
            measure_mono hsub
        _ ≤ coordLaw (F j.1) (Set.Iio 0 ×ˢ Set.univ) +
            coordLaw (F j.1) (Set.Icc 0 y.1 ×ˢ {w | d0 j w = true}) := measure_union_le _ _
        _ = ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true} := by
            unfold coordLaw
            rw [Measure.prod_prod, Measure.prod_prod, unif01_Iio0, zero_mul, zero_add,
              unif01_Icc0 y.1 hy1.1 (le_trans hy1.2.le hs1)]
    calc PP y.1 = ∏ j, (1 - ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true}) := rfl
      _ ≤ ∏ j ∈ Finset.univ.erase e, (1 - ENNReal.ofReal y.1 * (F j.1).prod unif01 {w | d0 j w = true}) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
          exact mul_le_of_le_one_left' tsub_le_self
      _ ≤ _ := Finset.prod_le_prod' fun j _ => hfac j
  calc (F e.1).prod unif01 (a e) * ∫⁻ r in Set.Ico 0 s, PP r
      = ∫⁻ y in A e, PP y.1 ∂(coordLaw (F e.1)) := by
        rw [← lintegral_indicator (hAm e)]
        have : ∀ y : ℝ × ℝ≥0 × ℝ, (A e).indicator (fun y => PP y.1) y =
            (Set.Ico 0 s).indicator PP y.1 * (a e).indicator 1 y.2 := by
          intro y
          by_cases h1 : y.1 ∈ Set.Ico 0 s <;> by_cases h2 : y.2 ∈ a e <;>
            simp [hAdef, Set.indicator, h1, h2]
        simp_rw [this]
        unfold coordLaw
        rw [lintegral_prod_mul (f := (Set.Ico 0 s).indicator PP) (g := (a e).indicator 1)
          ((hPPm.indicator measurableSet_Ico).aemeasurable)
          ((measurable_one.indicator (ham e)).aemeasurable)]
        rw [lintegral_indicator measurableSet_Ico, lintegral_indicator_one (ham e), mul_comm]
        congr 1
        unfold unif01
        rw [Measure.restrict_restrict measurableSet_Ico,
          Set.inter_eq_left.mpr (show Set.Ico (0:ℝ) s ⊆ Set.Icc 0 1 from
            fun r hr => ⟨hr.1, le_trans hr.2.le hs1⟩)]
    _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hAm e)] with y hy
        exact hpt y hy

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace CCProphetSec

/-- per-coordinate lexicographic cdf: `P((V, U) ≤lex (x, u))` -/
noncomputable def Gl (G : Measure ℝ≥0) (x : ℝ≥0) (u : ℝ) : ℝ≥0∞ :=
  (G.prod unif01) {w | toLex w ≤ toLex (x, u)}

lemma measurableSet_lexle (x : ℝ≥0) (u : ℝ) :
    MeasurableSet {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} := by
  have : {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} = (Set.Iio x ×ˢ Set.univ) ∪ ({x} ×ˢ Set.Iic u) := by
    ext w; simp [Prod.Lex.toLex_le_toLex]
  rw [this]
  exact (measurableSet_Iio.prod MeasurableSet.univ).union
    ((measurableSet_singleton x).prod measurableSet_Iic)

lemma Gl_eq (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : Gl G x u = G (Set.Iio x) + G {x} * ENNReal.ofReal u := by
  unfold Gl
  have : {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} = (Set.Iio x ×ˢ Set.univ) ∪ ({x} ×ˢ Set.Iic u) := by
    ext w; simp [Prod.Lex.toLex_le_toLex]
  rw [this, measure_union _ ((measurableSet_singleton x).prod measurableSet_Iic)]
  · rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, unif01_Iic u hu0 hu1]
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_singleton_iff] at h1 h2
    rw [h2.1] at h1; exact lt_irrefl _ h1.1

lemma Gl_one (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) :
    Gl G x 1 = G (Set.Iic x) := by
  have hd : Disjoint (Set.Iio x) ({x} : Set ℝ≥0) := Set.disjoint_singleton_right.mpr (by simp)
  rw [Gl_eq G x 1 zero_le_one le_rfl, ENNReal.ofReal_one, mul_one, ← Set.Iio_union_right,
    measure_union hd (measurableSet_singleton x)]

lemma Gl_zero (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) :
    Gl G x 0 = G (Set.Iio x) := by
  rw [Gl_eq G x 0 le_rfl zero_le_one]; simp

lemma Gl_mono (G : Measure ℝ≥0) {x x' : ℝ≥0} {u u' : ℝ} (h : toLex (x, u) ≤ toLex (x', u')) :
    Gl G x u ≤ Gl G x' u' :=
  measure_mono fun _ hw => le_trans hw h

lemma Gl_le_one (G : Measure ℝ≥0) [IsProbabilityMeasure G] (x : ℝ≥0) (u : ℝ) : Gl G x u ≤ 1 := by
  unfold Gl; exact prob_le_one

lemma lexCdf_eq {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (u : ℝ) : lexCdf F x u = ∏ i, (Gl (F i) x u).toReal := by
  unfold lexCdf
  have : {w : Fin n → ℝ≥0 × ℝ | ∀ i, toLex (w i) ≤ toLex (x, u)} =
      Set.univ.pi fun _ => {w : ℝ≥0 × ℝ | toLex w ≤ toLex (x, u)} := by
    ext w; simp
  rw [this, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

lemma lexCdf_mono {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    {x x' : ℝ≥0} {u u' : ℝ} (h : toLex (x, u) ≤ toLex (x', u')) :
    lexCdf F x u ≤ lexCdf F x' u' := by
  rw [lexCdf_eq F hF, lexCdf_eq F hF]
  apply Finset.prod_le_prod (fun i _ => ENNReal.toReal_nonneg)
  intro i _
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (by
    haveI := hF i; exact Gl_le_one _ _ _)) (Gl_mono _ h)

lemma lexCdf_nonneg {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (u : ℝ) : 0 ≤ lexCdf F x u := by
  rw [lexCdf_eq F hF]; exact Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg

/-- the polynomial in `u` that equals `lexCdf F x u` on `[0, 1]` -/
lemma lexCdf_poly {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    lexCdf F x u = ∏ i, ((F i (Set.Iio x)).toReal + (F i {x}).toReal * u) := by
  rw [lexCdf_eq F hF]
  apply Finset.prod_congr rfl
  intro i _
  haveI := hF i
  rw [Gl_eq _ x u hu0 hu1, ENNReal.toReal_add (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hu0]

lemma lexCdf_one {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) : lexCdf F x 1 = ∏ i, (F i (Set.Iic x)).toReal := by
  rw [lexCdf_eq F hF]
  apply Finset.prod_congr rfl
  intro i _; haveI := hF i; rw [Gl_one]

lemma lexCdf_zero {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) : lexCdf F x 0 = ∏ i, (F i (Set.Iio x)).toReal := by
  rw [lexCdf_eq F hF]
  apply Finset.prod_congr rfl
  intro i _; haveI := hF i; rw [Gl_zero]

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace CCProphetSec

lemma tendsto_prod_toReal {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (s : ℕ → Set ℝ≥0) (S : Set ℝ≥0)
    (h : ∀ i, Tendsto (fun m => F i (s m)) atTop (𝓝 (F i S))) :
    Tendsto (fun m => ∏ i, (F i (s m)).toReal) atTop (𝓝 (∏ i, (F i S).toReal)) := by
  apply tendsto_finset_prod
  intro i _
  haveI := hF i
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h i)

lemma exists_cdf_gt {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha : a < 1) : ∃ x : ℝ≥0, a < lexCdf F x 1 := by
  have hU : (⋃ m : ℕ, Set.Iic (m : ℝ≥0)) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge y
  have ht := tendsto_prod_toReal F hF (fun m : ℕ => Set.Iic (m : ℝ≥0)) Set.univ (fun i => by
    rw [← hU]
    exact tendsto_measure_iUnion_atTop (fun m m' h => Set.Iic_subset_Iic.mpr (by exact_mod_cast h)))
  have h1 : ∏ i, (F i Set.univ).toReal = 1 := by
    apply Finset.prod_eq_one; intro i _; haveI := hF i; simp
  rw [h1] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (lt_mem_nhds ha)).exists
  exact ⟨m, by rw [lexCdf_one F hF]; exact hm⟩

lemma blindTau_set_nonempty {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha : a < 1) : ({x : ℝ≥0 | a < lexCdf F x 1}).Nonempty :=
  exists_cdf_gt F hF a ha

lemma cdf_ge_at_tau {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha : a < 1) : a ≤ lexCdf F (blindTau F a) 1 := by
  set τ := blindTau F a with hτ
  have hne := blindTau_set_nonempty F hF a ha
  set s : ℕ → Set ℝ≥0 := fun m => Set.Iic (τ + 1 / ((m : ℝ≥0) + 1)) with hs
  have hI : (⋂ m, s m) = Set.Iic τ := by
    ext y; simp only [hs, Set.mem_iInter, Set.mem_Iic]
    constructor
    · intro h
      by_contra hy; push_neg at hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hy)
      have := h m
      have h2 : τ + 1 / ((m : ℝ≥0) + 1) < y := by
        calc τ + 1 / ((m : ℝ≥0) + 1) < τ + (y - τ) := by gcongr
          _ = y := add_tsub_cancel_of_le hy.le
      exact absurd this (not_le.mpr h2)
    · intro h m; exact le_trans h le_self_add
  have ht := tendsto_prod_toReal F hF s (Set.Iic τ) (fun i => by
    haveI := hF i
    rw [← hI]
    refine tendsto_measure_iInter_atTop (fun m => measurableSet_Iic.nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro m m' hmm'
    apply Set.Iic_subset_Iic.mpr
    gcongr)
  rw [lexCdf_one F hF]
  apply ge_of_tendsto' ht
  intro m
  rw [← lexCdf_one F hF]
  have hlt : τ < τ + 1 / ((m : ℝ≥0) + 1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨y, hy, hylt⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).mp hlt
  exact le_of_lt (lt_of_lt_of_le hy (lexCdf_mono F hF (Prod.Lex.toLex_le_toLex.mpr
    (Or.inl hylt))))

lemma cdf_le_of_lt_blindTau {n : ℕ} (F : Fin n → Measure ℝ≥0) (a : ℝ) (x : ℝ≥0)
    (h : x < blindTau F a) : lexCdf F x 1 ≤ a := by
  by_contra h'; push_neg at h'
  have : blindTau F a ≤ x := csInf_le (OrderBot.bddBelow {x : ℝ≥0 | a < lexCdf F x 1}) h'
  exact absurd this (not_le.mpr h)

lemma cdf0_le_at_tau {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (a : ℝ) (ha0 : 0 ≤ a) : lexCdf F (blindTau F a) 0 ≤ a := by
  set τ := blindTau F a with hτ
  rw [lexCdf_zero F hF]
  rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ τ) with h0 | h0
  · rw [← h0]
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)]
    exact ha0
  set s : ℕ → Set ℝ≥0 := fun m => Set.Iic (τ - 1 / ((m : ℝ≥0) + 1)) with hs
  have hU : (⋃ m, s m) = Set.Iio τ := by
    ext y; simp only [hs, Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨m, hm⟩
      exact lt_of_le_of_lt hm (tsub_lt_self h0 (by positivity))
    · intro hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hy)
      refine ⟨m, ?_⟩
      apply le_tsub_of_add_le_right
      calc y + 1 / ((m : ℝ≥0) + 1) ≤ y + (τ - y) := by gcongr
        _ = τ := add_tsub_cancel_of_le hy.le
  have ht := tendsto_prod_toReal F hF s (Set.Iio τ) (fun i => by
    rw [← hU]
    refine tendsto_measure_iUnion_atTop ?_
    intro m m' hmm'
    apply Set.Iic_subset_Iic.mpr
    apply tsub_le_tsub_left
    gcongr)
  apply le_of_tendsto' ht
  intro m
  rw [← lexCdf_one F hF]
  apply cdf_le_of_lt_blindTau
  exact tsub_lt_self h0 (by positivity)

end CCProphetSec

namespace CCProphetSec

/-- the polynomial extension of `u ↦ lexCdf F x u` -/
noncomputable def lexPoly {n : ℕ} (F : Fin n → Measure ℝ≥0) (x : ℝ≥0) (u : ℝ) : ℝ :=
  ∏ i, ((F i (Set.Iio x)).toReal + (F i {x}).toReal * u)

lemma continuous_lexPoly {n : ℕ} (F : Fin n → Measure ℝ≥0) (x : ℝ≥0) :
    Continuous (lexPoly F x) := by
  unfold lexPoly
  exact continuous_finset_prod _ fun i _ => continuous_const.add (continuous_const.mul continuous_id)

lemma tieSet_closed {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (x : ℝ≥0) (a : ℝ) : IsClosed {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F x u ≤ a} := by
  have : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F x u ≤ a} =
      Set.Icc 0 1 ∩ {u | lexPoly F x u ≤ a} := by
    ext u; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [lexPoly, ← lexCdf_poly F hF x u h1.1 h1.2]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [lexCdf_poly F hF x u h1.1 h1.2]; exact h2⟩
  rw [this]
  exact isClosed_Icc.inter (isClosed_le (continuous_lexPoly F x) continuous_const)

/-- the blind threshold is exact: `P(OPT ≤lex θ(a)) = a` -/
theorem blind_prop {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    blindTie F a ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a) (blindTie F a) = a := by
  set τ := blindTau F a with hτ
  set T := {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F τ u ≤ a} with hT
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, cdf0_le_at_tau F hF hn a ha0⟩
  have hbdd : BddAbove T := ⟨1, fun u hu => hu.1.2⟩
  have hmem : sSup T ∈ T := (tieSet_closed F hF τ a).csSup_mem ⟨0, h0T⟩ hbdd
  have htie : blindTie F a = sSup T := rfl
  rw [htie]
  refine ⟨hmem.1, le_antisymm hmem.2 ?_⟩
  rcases eq_or_lt_of_le hmem.1.2 with h1 | h1
  · rw [h1]; exact cdf_ge_at_tau F hF a ha1
  · -- for u ∈ (sSup T, 1], lexCdf > a; pass to the limit
    have hev : ∀ᶠ u in 𝓝[>] (sSup T), a < lexPoly F τ u := by
      filter_upwards [Ioo_mem_nhdsGT h1] with u hu
      have hu0 : 0 ≤ u := le_trans hmem.1.1 hu.1.le
      have hnot : u ∉ T := notMem_of_csSup_lt hu.1 hbdd
      simp only [hT, Set.mem_setOf_eq, not_and, not_le] at hnot
      have := hnot ⟨hu0, hu.2.le⟩
      rwa [lexCdf_poly F hF τ u hu0 hu.2.le] at this
    have hlim : Tendsto (lexPoly F τ) (𝓝[>] (sSup T)) (𝓝 (lexPoly F τ (sSup T))) :=
      ((continuous_lexPoly F τ).tendsto _).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim (hev.mono fun u hu => hu.le)
    rwa [lexPoly, ← lexCdf_poly F hF τ _ hmem.1.1 hmem.1.2] at this

lemma lt_blindTau {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (a : ℝ) (ha1 : a < 1) (x : ℝ≥0) (h : lexCdf F x 1 < a) : x < blindTau F a := by
  by_contra h'; push_neg at h'
  have h1 := cdf_ge_at_tau F hF a ha1
  have h2 := lexCdf_mono F hF (x := blindTau F a) (x' := x) (u := 1) (u' := 1)
    (Prod.Lex.toLex_le_toLex'.mpr ⟨h', fun _ => le_rfl⟩)
  linarith

lemma blindTau_mono {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    {a a' : ℝ} (ha' : a' < 1) (h : a ≤ a') : blindTau F a ≤ blindTau F a' := by
  apply csInf_le_csInf (OrderBot.bddBelow _) (blindTau_set_nonempty F hF a' ha')
  intro x hx; exact lt_of_le_of_lt h hx

lemma blind_lex_mono {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hn : 0 < n) {a a' : ℝ} (ha0 : 0 ≤ a) (ha' : a' < 1) (h : a ≤ a') :
    toLex (blindTau F a, blindTie F a) ≤ toLex (blindTau F a', blindTie F a') := by
  rcases lt_or_eq_of_le (blindTau_mono F hF ha' h) with hlt | heq
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
  · refine Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨heq, ?_⟩)
    have hT' : BddAbove {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a') u ≤ a'} :=
      ⟨1, fun u hu => hu.1.2⟩
    have h0 : (0:ℝ) ∈ {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a) u ≤ a} :=
      ⟨⟨le_rfl, zero_le_one⟩, cdf0_le_at_tau F hF hn a ha0⟩
    unfold blindTie
    rw [← heq]
    apply csSup_le_csSup (by rw [← heq] at hT'; exact hT') ⟨0, h0⟩
    intro u hu
    exact ⟨hu.1, le_trans hu.2 h⟩

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

lemma integral_exp_neg_mul (c s : ℝ) (hc : c ≠ 0) :
    ∫ x in (0:ℝ)..s, Real.exp (-c * x) = (1 - Real.exp (-c * s)) / c := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := s) Real.exp (c := -c) (neg_ne_zero.mpr hc)
  rw [h, integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

lemma lintegral_exp_ge (k : ℕ) (hk : 2 ≤ k) :
    ENNReal.ofReal (1 / k) ≤ ∫⁻ r in Set.Ico 0 (2 / (k:ℝ)), ENNReal.ofReal (Real.exp (-(k * Real.log 2) * r)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : (k:ℝ) * Real.log 2 ≠ 0 := by positivity
  have hs : (0:ℝ) ≤ 2 / k := by positivity
  rw [setLIntegral_congr (Ico_ae_eq_Ioc), ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hs, integral_exp_neg_mul _ _ hc]
    apply ENNReal.ofReal_le_ofReal
    have e1 : -(k * Real.log 2) * (2 / k) = -(2 * Real.log 2) := by field_simp
    rw [e1, show -(2 * Real.log 2) = Real.log (1/4) by
      rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring]
    rw [Real.exp_log (by norm_num)]
    have := Real.log_two_lt_d9
    rw [div_le_div_iff₀ hk0 (by positivity)]
    nlinarith
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun r => (Real.exp_pos _).le

/-- union bound for the prophet -/
lemma opt_tail_le {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i)) (v : ℝ) (hv : 0 ≤ v) :
    (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤ ∑ i, F i {x | v < (x : ℝ)} := by
  have hsub : {w : Fin n → ℝ≥0 | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ⊆
      ⋃ i, (fun w => w i) ⁻¹' {x | v < (x : ℝ)} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq]
    by_contra h; push_neg at h
    have : ((Finset.univ.sup w : ℝ≥0) : ℝ) ≤ v := by
      have : Finset.univ.sup w ≤ ⟨v, hv⟩ := Finset.sup_le fun i _ => by
        have := h i; exact_mod_cast this
      exact_mod_cast this
    linarith
  calc (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
      ≤ (Measure.pi F) (⋃ i, (fun w => w i) ⁻¹' {x | v < (x : ℝ)}) := measure_mono hsub
    _ ≤ ∑ i, (Measure.pi F) ((fun w => w i) ⁻¹' {x | v < (x : ℝ)}) := measure_iUnion_fintype_le _ _
    _ = ∑ i, F i {x | v < (x : ℝ)} := by
        apply Finset.sum_congr rfl; intro i _
        exact (measurePreserving_eval F i).measure_preimage
          (measurableSet_lt measurable_const measurable_coe_nnreal_real).nullMeasurableSet

end CCProphetSec

namespace CCProphetSec

lemma prod_ge_exp {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg0 : ∀ e, 0 ≤ g e) (hg1 : ∀ e, g e ≤ 1)
    (P : ℝ) (hP0 : 0 < P) (hP : P ≤ ∏ e, g e) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp (Real.log P * r) ≤ ∏ e, (1 - r * (1 - g e)) := by
  rw [← Real.rpow_def_of_pos hP0]
  calc P ^ r ≤ (∏ e, g e) ^ r := Real.rpow_le_rpow hP0.le hP hr0
    _ = ∏ e, g e ^ r := (Real.finsetProd_rpow _ _ (fun e _ => hg0 e) r).symm
    _ ≤ ∏ e, (1 - r * (1 - g e)) := by
        apply Finset.prod_le_prod (fun e _ => Real.rpow_nonneg (hg0 e) _)
        intro e _
        have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - r) (w₂ := r) (p₁ := 1) (p₂ := g e)
          (by linarith) hr0 zero_le_one (hg0 e) (by ring)
        rw [Real.one_rpow, one_mul] at this
        linarith

lemma ennreal_factor (r g : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    1 - ENNReal.ofReal r * (1 - ENNReal.ofReal g) = ENNReal.ofReal (1 - r * (1 - g)) := by
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal g = ENNReal.ofReal (1 - g) := by
    rw [ENNReal.ofReal_sub _ hg0, ENNReal.ofReal_one]
  rw [h1, ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (mul_nonneg hr0 (by linarith))]

/-- Case A: below-threshold values are all accepted on the constant-threshold window `[0, 2/k)`. -/
theorem caseA {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hk : 2 ≤ k) (d : ℝ × ℝ≥0 × ℝ → Bool) (hd : Measurable d) (τ0 : ℝ≥0) (u0 : ℝ)
    (hconst : ∀ r ∈ Set.Ico 0 (2 / (k:ℝ)), ∀ w, d (r, w) = d (0, w))
    (hG : ∀ i, (F i).prod unif01 {w | d (0, w) = false} = Gl (F i) τ0 u0)
    (hhalf : 1 / 2 ≤ lexCdf F τ0 u0) (v : ℝ) (hv0 : 0 ≤ v)
    (hacc : ∀ i, (F i).prod unif01 {w | d (0, w) = true ∧ v < (w.1 : ℝ)} = F i {x | v < (x : ℝ)}) :
    (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤
      inputLaw n k F {x | v < (reward (localRule fun _ => d) x : ℝ)} := by
  classical
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs0 : (0:ℝ) ≤ 2 / k := by positivity
  have hs1 : 2 / (k:ℝ) ≤ 1 := by
    rw [div_le_one hk0]; exact_mod_cast hk
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  have hdm0 : Measurable fun w : ℝ≥0 × ℝ => d (0, w) := hd.comp (measurable_const.prodMk measurable_id)
  have E := engine_const (k := k) F hF (fun _ => d) (fun _ => hd) v (2 / k) hs0 hs1 (fun _ w => d (0, w))
    (fun _ => hdm0) (fun _ r w hr => hconst r hr w)
  refine le_trans ?_ E
  simp only [hacc]
  -- acceptance probabilities
  have hT : ∀ i, (F i).prod unif01 {w | d (0, w) = true} = 1 - Gl (F i) τ0 u0 := by
    intro i
    have hm : MeasurableSet {w : ℝ≥0 × ℝ | d (0, w) = false} := hdm0 (measurableSet_singleton false)
    rw [← hG i, ← prob_compl_eq_one_sub hm]
    congr 1; ext w; simp
  simp only [hT]
  set g : Fin n → ℝ := fun i => (Gl (F i) τ0 u0).toReal with hgdef
  have hg0 : ∀ i, 0 ≤ g i := fun i => ENNReal.toReal_nonneg
  have hg1 : ∀ i, g i ≤ 1 := fun i => by
    haveI := hF i
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact Gl_le_one _ _ _)
  have hGl : ∀ i, Gl (F i) τ0 u0 = ENNReal.ofReal (g i) := fun i => by
    haveI := hF i
    rw [hgdef, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))]
  have hprod : (1/2 : ℝ) ^ k ≤ ∏ e : Fin n × Fin k, g e.1 := by
    rw [Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_pow]
    apply pow_le_pow_left₀ (by norm_num)
    rw [← lexCdf_eq F hF]; exact hhalf
  have hint : ENNReal.ofReal (1 / k) ≤ ∫⁻ r in Set.Ico 0 (2 / (k:ℝ)),
      ∏ j : Fin n × Fin k, (1 - ENNReal.ofReal r * (1 - Gl (F j.1) τ0 u0)) := by
    refine le_trans (lintegral_exp_ge k hk) ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := le_trans hr.2.le hs1
    simp only [hGl]
    rw [Finset.prod_congr rfl (fun j _ => ennreal_factor r (g j.1) hr0 hr1 (hg0 _) (hg1 _)),
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ => by
        have := hg0 j.1; have := hg1 j.1; nlinarith)]
    apply ENNReal.ofReal_le_ofReal
    have := prod_ge_exp (fun e : Fin n × Fin k => g e.1) (fun e => hg0 _) (fun e => hg1 _)
      ((1/2:ℝ)^k) (by positivity) hprod r hr0 hr1
    convert this using 2
    rw [Real.log_pow, show Real.log (1/2) = - Real.log 2 by
      rw [one_div, Real.log_inv]]
    ring
  calc (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
      ≤ ∑ i, F i {x | v < (x : ℝ)} := opt_tail_le F hF v hv0
    _ = ∑ e : Fin n × Fin k, F e.1 {x | v < (x : ℝ)} * ENNReal.ofReal (1 / k) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_comm, mul_assoc]
        have : ENNReal.ofReal (1 / k) * (k : ℝ≥0∞) = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div,
            inv_mul_cancel₀ hk0.ne', ENNReal.ofReal_one]
        rw [this, mul_one]
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro e _
        gcongr

end CCProphetSec



open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace CCProphetSec

/-- the per-coordinate decision of `timeRule τ u` -/
noncomputable def tdec (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) : Bool := by
  classical
  exact decide (τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2))

lemma timeRule_eq_local {n k : ℕ} (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) :
    timeRule (n := n) (k := k) τ u = localRule fun _ => tdec τ u := rfl

lemma tdec_true (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) :
    tdec τ u y = true ↔ (τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)) := by
  unfold tdec; simp

lemma tdec_false (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (y : ℝ × ℝ≥0 × ℝ) :
    tdec τ u y = false ↔ toLex y.2 ≤ toLex (τ y.1, u y.1) := by
  rw [Prod.Lex.toLex_le_toLex]
  unfold tdec
  simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 h⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨h.le, fun h' => absurd h' (ne_of_lt h)⟩
    · exact ⟨h1.le, fun _ => h2⟩

lemma measurable_tdec (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (hτ : Measurable τ) (hu : Measurable u) :
    Measurable (tdec τ u) := by
  apply measurable_to_countable'
  intro b
  have h1 : MeasurableSet {y : ℝ × ℝ≥0 × ℝ | τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)} := by
    refine (measurableSet_lt (hτ.comp measurable_fst) measurable_snd.fst).union
      ((measurableSet_eq_fun measurable_snd.fst (hτ.comp measurable_fst)).inter
        (measurableSet_lt (hu.comp measurable_fst) measurable_snd.snd))
  cases b
  · have : tdec τ u ⁻¹' {false} = {y | τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)}ᶜ := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_setOf_eq]; rw [← tdec_true]; simp
    rw [this]; exact h1.compl
  · have : tdec τ u ⁻¹' {true} = {y | τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]; rw [tdec_true]
    rw [this]; exact h1

lemma tdec_G (G : Measure ℝ≥0) (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (r : ℝ) :
    (G.prod unif01) {w | tdec τ u (r, w) = false} = Gl G (τ r) (u r) := by
  unfold Gl; congr 1; ext w; simp only [Set.mem_setOf_eq]; rw [tdec_false]

lemma tdec_acc (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (r v : ℝ)
    (hv : (τ r : ℝ) ≤ v) :
    (G.prod unif01) {w | tdec τ u (r, w) = true ∧ v < (w.1 : ℝ)} = G {x | v < (x : ℝ)} := by
  have : {w : ℝ≥0 × ℝ | tdec τ u (r, w) = true ∧ v < (w.1 : ℝ)} = {x : ℝ≥0 | v < (x : ℝ)} ×ˢ Set.univ := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨(tdec_true _ _ _).mpr (Or.inl ?_), h⟩
      have : (τ r : ℝ) < w.1 := lt_of_le_of_lt hv h
      exact_mod_cast this
  rw [this, Measure.prod_prod, measure_univ, mul_one]

lemma expectedOpt_zero (F : Fin 0 → Measure ℝ≥0) : expectedOpt F = 0 := by
  unfold expectedOpt; simp

lemma unif01_Ici1 : unif01 (Set.Ici 1) = 0 := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici (1:ℝ) ∩ Set.Icc 0 1 = {1} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, _, h3⟩; linarith
    · rintro rfl; norm_num
  rw [this]; simp

/-- Upper bound of Theorem 3.1: the blind single-threshold rule with `α ≡ 1/2` reaches
`(1 - ε)·E[OPT]` on `k ≥ 2` copies once `2^{-k} ≤ ε`. -/
theorem blind_half_value {n k : ℕ} (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (hk : 2 ≤ k) (ε : ℝ) (hε : (1/2 : ℝ) ^ k ≤ ε) :
    ENNReal.ofReal (1 - ε) * expectedOpt F ≤ value n k F (blindRule F fun _ => (1/2 : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [expectedOpt_zero, mul_zero]; exact zero_le
  set τ0 := blindTau F (1/2 : ℝ) with hτ0
  set u0 := blindTie F (1/2 : ℝ) with hu0
  obtain ⟨hu01, hcdf⟩ := blind_prop F hF hn (1/2) (by norm_num) (by norm_num)
  have hD : blindRule (n := n) (k := k) F (fun _ => (1/2 : ℝ)) =
      localRule fun _ => tdec (fun _ => τ0) (fun _ => u0) := rfl
  have hdm : Measurable (tdec (fun _ => τ0) (fun _ => u0)) :=
    measurable_tdec _ _ measurable_const measurable_const
  rw [hD]
  apply value_ge_of_tail F _ (fun e => hdm.comp (measurable_pi_apply e))
  intro v hv
  haveI : ∀ i, IsProbabilityMeasure ((F i).prod unif01) := fun i => by
    haveI := hF i; infer_instance
  have hP1 : (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} ≤ 1 := prob_le_one
  rcases le_or_gt (τ0 : ℝ) v with hvτ | hvτ
  · -- Case A
    have := caseA F hF hk (tdec (fun _ => τ0) (fun _ => u0)) hdm τ0 u0
      (fun r _ w => rfl) (fun i => tdec_G _ _ _ 0) (by rw [hcdf]) v hv.le
      (fun i => by haveI := hF i; exact tdec_acc _ _ _ 0 v hvτ)
    refine le_trans ?_ this
    calc ENNReal.ofReal (1 - ε) * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
        ≤ 1 * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)} := by
          gcongr; rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
          have : (0:ℝ) ≤ (1/2)^k := by positivity
          linarith
      _ = _ := one_mul _
  · -- Case B: box bound on [0,1)
    have hbox := box_bound (k := k) F hF (fun _ => tdec (fun _ => τ0) (fun _ => u0)) (fun _ => hdm) v 1
      (fun e y _ hy => by
        rw [tdec_true] at hy
        rcases hy with h | ⟨h, _⟩
        · have : (τ0 : ℝ) < y.2.1 := by exact_mod_cast h
          linarith
        · have : (y.2.1 : ℝ) = τ0 := by exact_mod_cast h
          linarith)
    refine le_trans ?_ hbox
    have hfac : ∀ e : Fin n × Fin k, coordLaw (F e.1)
        {z | ¬ (z.1 < 1 ∧ tdec (fun _ => τ0) (fun _ => u0) z = true)} ≤ Gl (F e.1) τ0 u0 := by
      intro e
      have hsub : {z : ℝ × ℝ≥0 × ℝ | ¬ (z.1 < 1 ∧ tdec (fun _ => τ0) (fun _ => u0) z = true)} ⊆
          (Set.Ici 1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ {w | tdec (fun _ => τ0) (fun _ => u0) (0, w) = false}) := by
        intro z hz
        simp only [Set.mem_setOf_eq, not_and] at hz
        by_cases h1 : z.1 < 1
        · right
          refine ⟨trivial, ?_⟩
          have := hz h1
          simp only [Set.mem_setOf_eq, Bool.not_eq_true] at this ⊢
          exact this
        · left; exact ⟨not_lt.mp h1, trivial⟩
      calc _ ≤ coordLaw (F e.1) ((Set.Ici 1 ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {w | tdec (fun _ => τ0) (fun _ => u0) (0, w) = false})) := measure_mono hsub
        _ ≤ coordLaw (F e.1) (Set.Ici 1 ×ˢ Set.univ) + coordLaw (F e.1)
            (Set.univ ×ˢ {w | tdec (fun _ => τ0) (fun _ => u0) (0, w) = false}) := measure_union_le _ _
        _ = Gl (F e.1) τ0 u0 := by
          unfold coordLaw
          rw [Measure.prod_prod, Measure.prod_prod, unif01_Ici1, zero_mul, zero_add, measure_univ,
            one_mul, tdec_G]
    have hprodG : ∏ e : Fin n × Fin k, Gl (F e.1) τ0 u0 = ENNReal.ofReal ((1/2 : ℝ) ^ k) := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow, ENNReal.ofReal_pow (by norm_num), ← hcdf, lexCdf_eq F hF,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      congr 1
      apply Finset.prod_congr rfl; intro i _
      haveI := hF i
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Gl_le_one _ _ _))]
    calc ENNReal.ofReal (1 - ε) * (Measure.pi F) {w | v < ((Finset.univ.sup w : ℝ≥0) : ℝ)}
        ≤ ENNReal.ofReal (1 - ε) * 1 := by gcongr
      _ = 1 - ENNReal.ofReal ε := by
          rw [mul_one, ← ENNReal.ofReal_one]
          rcases le_or_gt 0 ε with h0 | h0
          · rw [ENNReal.ofReal_sub _ h0]
          · exfalso; have : (0:ℝ) < (1/2)^k := by positivity
            linarith
      _ ≤ 1 - ∏ e : Fin n × Fin k, Gl (F e.1) τ0 u0 := by
          rw [hprodG]; gcongr
      _ ≤ 1 - ∏ e : Fin n × Fin k, coordLaw (F e.1)
            {z | ¬ (z.1 < 1 ∧ tdec (fun _ => τ0) (fun _ => u0) z = true)} := by
          gcongr with e; exact hfac e

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- independence of one coordinate from an event that ignores this coordinate -/
lemma pi_indep {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (e : ι) (A : Set α) (hA : MeasurableSet A)
    (B : Set (ι → α)) (hB : MeasurableSet B)
    (hBe : ∀ x c, Function.update x e c ∈ B ↔ x ∈ B) :
    Measure.pi μ {x | x e ∈ A ∧ x ∈ B} = μ e A * Measure.pi μ B := by
  let p : ι → Prop := fun j => j = e
  have hΦ := measurePreserving_piEquivPiSubtypeProd μ p
  set Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p with hΦdef
  have hS : MeasurableSet {x : ι → α | x e ∈ A ∧ x ∈ B} :=
    (measurable_pi_apply e hA).inter hB
  have hupd : ∀ (f f' : ∀ i : Subtype p, α) (z : ∀ i : {i // ¬ p i}, α),
      Φ.symm (f', z) = Function.update (Φ.symm (f, z)) e (f' ⟨e, rfl⟩) := by
    intro f f' z
    funext j
    by_cases hj : j = e
    · subst hj
      simp [Φ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p]
    · simp [Φ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hj]
  set m : (∀ i : Subtype p, α) → ℝ≥0∞ := fun f =>
    (Measure.pi fun i : {i // ¬ p i} => μ i) (Prod.mk f ⁻¹' (Φ.symm ⁻¹' B)) with hm
  have hmconst : ∀ f f', m f = m f' := by
    intro f f'
    simp only [hm]
    congr 1
    ext z
    simp only [Set.mem_preimage]
    rw [hupd f f' z, hBe]
  obtain ⟨f0⟩ : Nonempty (∀ i : Subtype p, α) := by
    have : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := μ e)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
      exact zero_ne_one this
    exact ⟨fun _ => Classical.arbitrary α⟩
  have hpre : ∀ S : Set (ι → α), MeasurableSet S → Measure.pi μ S =
      ∫⁻ f, (Measure.pi fun i : {i // ¬ p i} => μ i) (Prod.mk f ⁻¹' (Φ.symm ⁻¹' S))
        ∂(Measure.pi fun i : Subtype p => μ i) := by
    intro S hS
    rw [← (hΦ.symm _).measure_preimage_equiv S]
    rw [Measure.prod_apply (Φ.symm.measurable hS)]
    congr 1
    congr 1
    exact Subsingleton.elim _ _
  have hB' : Measure.pi μ B = m f0 := by
    rw [hpre B hB]
    simp_rw [show ∀ f, (Measure.pi fun i : {i // ¬ p i} => μ i) (Prod.mk f ⁻¹' (Φ.symm ⁻¹' B)) = m f0
      from fun f => hmconst f f0]
    rw [lintegral_const, measure_univ, mul_one]
  have hS' : ∀ f : (∀ i : Subtype p, α),
      (Measure.pi fun i : {i // ¬ p i} => μ i)
        (Prod.mk f ⁻¹' (Φ.symm ⁻¹' {x : ι → α | x e ∈ A ∧ x ∈ B})) =
        A.indicator (fun _ => m f0) (f ⟨e, rfl⟩) := by
    intro f
    have he : ∀ z, (Φ.symm (f, z)) e = f ⟨e, rfl⟩ := by
      intro z
      simp [Φ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p]
    by_cases hf : f ⟨e, rfl⟩ ∈ A
    · rw [Set.indicator_of_mem hf, ← hmconst f f0]
      congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, he z, hf, true_and]
    · rw [Set.indicator_of_notMem hf]
      have : Prod.mk f ⁻¹' (Φ.symm ⁻¹' {x : ι → α | x e ∈ A ∧ x ∈ B}) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, he z, hf, false_and, Set.mem_empty_iff_false]
      rw [this, measure_empty]
  rw [hpre _ hS]
  simp_rw [hS']
  have hev := measurePreserving_eval (fun i : Subtype p => μ i) ⟨e, rfl⟩
  have h2 := hev.lintegral_comp ((measurable_const (a := m f0)).indicator hA)
  simp only [Function.eval] at h2
  rw [hB']
  trans ∫⁻ b, A.indicator (fun _ => m f0) b ∂(μ e)
  · convert h2
  rw [lintegral_indicator hA, setLIntegral_const, mul_comm]

/-- engine for general rules: disjoint "first accepted and large" events -/
lemma engine_gen {n k : ℕ} (F : Fin n → Measure ℝ≥0) (D : Rule n k) (v : ℝ)
    (A : Fin n × Fin k → Set (Fin n × Fin k → ℝ × ℝ≥0 × ℝ)) (hA : ∀ e, MeasurableSet (A e))
    (hAD : ∀ e x, x ∈ A e → D e x = true ∧ v < ((x e).2.1 : ℝ) ∧
      ∀ e', e' ≠ e → ¬ ((x e').1 ≤ (x e).1 ∧ D e' x = true)) :
    ∑ e, inputLaw n k F (A e) ≤ inputLaw n k F {x | v < (reward D x : ℝ)} := by
  classical
  rw [← measure_biUnion_finset]
  · apply measure_mono
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx
    obtain ⟨e, he⟩ := hx
    obtain ⟨h1, h2, h3⟩ := hAD e x he
    show v < (reward D x : ℝ)
    rw [reward_eq_first D x e h1]
    · exact h2
    · intro e' hne hD'
      by_contra hc
      exact h3 e' hne ⟨not_lt.mp hc, hD'⟩
  · intro e _ e' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    obtain ⟨h1, -, h3⟩ := hAD e x hx
    obtain ⟨h1', -, h3'⟩ := hAD e' x hx'
    have a := h3 e' (Ne.symm hne)
    have b := h3' e hne
    rw [h1'] at a; rw [h1] at b
    simp only [and_true, not_le] at a b
    linarith
  · intro e _; exact hA e

/-- conditioning on the arrival times: the "no acceptance on a time-determined set" bound -/
lemma timecond_bound {ι β : Type*} [Fintype ι] [MeasurableSpace β] (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (ν i)] (P : ι → (ι → ℝ) → Prop) [∀ i t, Decidable (P i t)]
    (hP : ∀ i, MeasurableSet {t | P i t})
    (R : ι → Set β) (hR : ∀ i, MeasurableSet (R i)) (c : ℝ≥0∞)
    (hc : ∀ t, ∏ i, (if P i t then ν i (R i) else 1) ≤ c) :
    Measure.pi (fun i => unif01.prod (ν i)) {x | ∀ i, P i (fun j => (x j).1) → (x i).2 ∈ R i} ≤ c := by
  have hΦ := measurePreserving_arrowProdEquivProdArrow ℝ β ι (fun _ => unif01) ν
  set S' : Set ((ι → ℝ) × (ι → β)) := {p | ∀ i, P i p.1 → p.2 i ∈ R i} with hS'def
  have hS' : MeasurableSet S' := by
    have : S' = ⋂ i, ((Prod.fst ⁻¹' {t | P i t})ᶜ ∪ {p : (ι → ℝ) × (ι → β) | p.2 i ∈ R i}) := by
      ext p; simp only [hS'def, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Set.mem_preimage]
      exact forall_congr' fun i => imp_iff_not_or
    rw [this]
    exact MeasurableSet.iInter fun i => ((hP i).preimage measurable_fst).compl.union
      ((((measurable_pi_apply i).comp measurable_snd :
        Measurable fun p : (ι → ℝ) × (ι → β) => p.2 i)) (hR i))
  have hpre : {x : ι → ℝ × β | ∀ i, P i (fun j => (x j).1) → (x i).2 ∈ R i} =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ β ι) ⁻¹' S' := rfl
  rw [hpre, hΦ.measure_preimage hS'.nullMeasurableSet, Measure.prod_apply hS']
  calc ∫⁻ t, (Measure.pi ν) (Prod.mk t ⁻¹' S') ∂(Measure.pi fun _ : ι => unif01)
      ≤ ∫⁻ _, c ∂(Measure.pi fun _ : ι => unif01) := by
        apply lintegral_mono
        intro t
        show (Measure.pi ν) (Prod.mk t ⁻¹' S') ≤ c
        have : Prod.mk t ⁻¹' S' = Set.univ.pi fun i => if P i t then R i else Set.univ := by
          ext y
          simp only [Set.mem_preimage, hS'def, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
            true_implies]
          refine forall_congr' fun i => ?_
          by_cases h : P i t <;> simp [h]
        rw [this, Measure.pi_pi]
        refine le_trans (le_of_eq ?_) (hc t)
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases h : P i t <;> simp [h]
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- Lemma 2.1-type inequality -/
lemma prod_one_sub_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg0 : ∀ i, 0 ≤ g i)
    (hg1 : ∀ i, g i ≤ 1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∏ i ∈ s, (1 - r * (1 - g i)) ≤ 1 - r * (1 - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hP0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i _ => hg0 i
    have hP1 : ∏ i ∈ s, g i ≤ 1 := Finset.prod_le_one (fun i _ => hg0 i) fun i _ => hg1 i
    have hfa : 0 ≤ 1 - r * (1 - g a) := by nlinarith [hg0 a, hg1 a]
    calc (1 - r * (1 - g a)) * ∏ i ∈ s, (1 - r * (1 - g i))
        ≤ (1 - r * (1 - g a)) * (1 - r * (1 - ∏ i ∈ s, g i)) := mul_le_mul_of_nonneg_left ih hfa
      _ ≤ 1 - r * (1 - g a * ∏ i ∈ s, g i) := by
        nlinarith [mul_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hr1))
          (mul_nonneg (sub_nonneg.mpr (hg1 a)) (sub_nonneg.mpr hP1))]

/-- the rewards in phase 2 (less than `L` weight still to come) carry weight at least `L` -/
lemma phase2_weight {ι : Type*} [Fintype ι] (t : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (L : ℝ)
    (hL : L ≤ ∑ i, w i) :
    L ≤ ∑ i, if (∑ j, if t i < t j then w j else 0) < L then w i else 0 := by
  classical
  set Q := Finset.univ.filter fun i => ¬ (∑ j, if t i < t j then w j else 0) < L with hQ
  by_cases hQe : Q.Nonempty
  · obtain ⟨f, hfQ, hfmax⟩ := Finset.exists_max_image Q t hQe
    have hf : L ≤ ∑ j, if t f < t j then w j else 0 := by
      simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hfQ
      exact hfQ
    refine hf.trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj : t f < t j
    · have hjQ : j ∉ Q := fun hjQ => absurd (hfmax j hjQ) (not_le.mpr hj)
      simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjQ
      simp [hj, hjQ]
    · simp only [hj, if_false]
      split_ifs <;> simp [hw j]
  · rw [Finset.not_nonempty_iff_eq_empty] at hQe
    refine hL.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    have : i ∉ Q := by rw [hQe]; simp
    simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
    simp [this]

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- an event that ignores coordinate `e` has the same probability under two product measures
that agree off `e` -/
lemma pi_ignore {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ μ' : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (μ' i)]
    (e : ι) (hμ : ∀ j, j ≠ e → μ j = μ' j)
    (B : Set (ι → α)) (hB : MeasurableSet B) (hBe : ∀ x c, Function.update x e c ∈ B ↔ x ∈ B) :
    Measure.pi μ B = Measure.pi μ' B := by
  let p : ι → Prop := fun j => j = e
  set Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p with hΦdef
  have hupd : ∀ (f f' : ∀ i : Subtype p, α) (z : ∀ i : {i // ¬ p i}, α),
      Φ.symm (f', z) = Function.update (Φ.symm (f, z)) e (f' ⟨e, rfl⟩) := by
    intro f f' z
    funext j
    by_cases hj : j = e
    · subst hj
      simp [Φ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p]
    · simp [Φ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hj]
  have key : ∀ (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (f0 : ∀ i : Subtype p, α),
      Measure.pi ν B = (Measure.pi fun i : {i // ¬ p i} => ν i) (Prod.mk f0 ⁻¹' (Φ.symm ⁻¹' B)) := by
    intro ν _ f0
    have hΦ := measurePreserving_piEquivPiSubtypeProd ν p
    rw [← (hΦ.symm _).measure_preimage_equiv B, Measure.prod_apply (Φ.symm.measurable hB)]
    have hc : ∀ f : (∀ i : Subtype p, α),
        (Measure.pi fun i : {i // ¬ p i} => ν i) (Prod.mk f ⁻¹' (Φ.symm ⁻¹' B)) =
        (Measure.pi fun i : {i // ¬ p i} => ν i) (Prod.mk f0 ⁻¹' (Φ.symm ⁻¹' B)) := by
      intro f
      congr 1
      ext z
      simp only [Set.mem_preimage]
      rw [hupd f0 f z, hBe]
    simp_rw [hc]
    rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨f0⟩ : Nonempty (∀ i : Subtype p, α) := by
    have : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := μ e)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
      exact zero_ne_one this
    exact ⟨fun _ => Classical.arbitrary α⟩
  rw [key μ f0, key μ' f0]
  congr 2
  funext i
  exact hμ i.1 i.2

/-- **Observation 2.1** of Ezra–Garbuz: `Pr[T ≥ t_e | t_e = t] ≥ Pr[T ≥ t]` -/
theorem obs21_main (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (n k : ℕ)
    (F : Fin n → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (F i)] (e : Fin n × Fin k) (t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    inputLaw n k F {x | t ≤ stopTime (timeRule τ (fun _ => 1)) x} ≤
      inputLawFix n k F e t {x | (x e).1 ≤ stopTime (timeRule τ (fun _ => 1)) x} := by
  classical
  set D : Rule n k := timeRule τ (fun _ => 1) with hD
  have hDl : ∀ e' x, D e' x = tdec τ (fun _ => 1) (x e') := fun e' x => rfl
  have hdm : Measurable (tdec τ (fun _ => (1:ℝ))) := measurable_tdec τ _ hτ measurable_const
  set E := {x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ | ∀ e', e' ≠ e → D e' x = true → t ≤ (x e').1}
    with hEdef
  have hEm : MeasurableSet E := by
    have : E = ⋂ e', ⋂ (_ : e' ≠ e), (fun x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ => x e') ⁻¹'
        ({y | tdec τ (fun _ => 1) y = true}ᶜ ∪ {y | t ≤ y.1}) := by
      ext x
      simp only [hEdef, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_union,
        Set.mem_compl_iff, hDl]
      refine forall_congr' fun e' => forall_congr' fun _ => ?_
      tauto
    rw [this]
    exact MeasurableSet.iInter fun e' => MeasurableSet.iInter fun _ =>
      measurable_pi_apply e' ((hdm (measurableSet_singleton true)).compl.union
        (measurableSet_le measurable_const measurable_fst))
  have hEe : ∀ x c, Function.update x e c ∈ E ↔ x ∈ E := by
    intro x c
    simp only [hEdef, Set.mem_ofPred_eq, hDl]
    refine forall_congr' fun e' => forall_congr' fun he' => ?_
    rw [Function.update_of_ne he']
  -- step 1
  have h1 : {x | t ≤ stopTime D x} ⊆ E := by
    intro x hx e' _ hD'
    exact le_trans hx (stopTime_le D x e' hD')
  -- step 2
  have h2 : E ∩ {x | (x e).1 = t} ⊆ {x | (x e).1 ≤ stopTime D x} := by
    rintro x ⟨hE, hxe⟩
    simp only [Set.mem_ofPred_eq] at hxe ⊢
    by_cases hne : (Finset.univ.filter fun e => D e x = true).Nonempty
    · obtain ⟨e0, he0⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he0
      obtain ⟨e', he', hst⟩ := le_stopTime D x e0 he0
      rw [← hst]
      by_cases hee : e' = e
      · rw [hee]
      · rw [hxe]; exact hE e' hee he'
    · unfold stopTime
      rw [dif_neg hne, hxe]
      exact ht.2.le
  -- step 3: same probability of `E` under both laws
  set μ : Fin n × Fin k → Measure (ℝ × ℝ≥0 × ℝ) := fun e' => unif01.prod ((F e'.1).prod unif01)
  set μ' : Fin n × Fin k → Measure (ℝ × ℝ≥0 × ℝ) := fun e' =>
    (if e' = e then Measure.dirac t else unif01).prod ((F e'.1).prod unif01) with hμ'
  have : ∀ i, IsProbabilityMeasure (μ' i) := by
    intro i; simp only [hμ']; split_ifs <;> infer_instance
  have h3 : inputLaw n k F E = inputLawFix n k F e t E := by
    show Measure.pi μ E = Measure.pi μ' E
    exact pi_ignore μ μ' e (fun j hj => by simp only [μ, hμ', if_neg hj]) E hEm hEe
  -- step 4: `t_e = t` almost surely under the fixed law
  have h4 : inputLawFix n k F e t {x | (x e).1 = t}ᶜ = 0 := by
    show Measure.pi μ' _ = 0
    have hset : {x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ | (x e).1 = t}ᶜ =
        (fun x => x e) ⁻¹' ({t}ᶜ ×ˢ Set.univ) := by
      ext x; simp
    rw [hset, (measurePreserving_eval μ' e).measure_preimage
      ((measurableSet_singleton t).compl.prod MeasurableSet.univ).nullMeasurableSet]
    simp only [hμ']
    rw [Measure.prod_prod]
    simp [Measure.dirac_apply' _ (measurableSet_singleton t).compl]
  calc inputLaw n k F {x | t ≤ stopTime D x} ≤ inputLaw n k F E := measure_mono h1
    _ = inputLawFix n k F e t E := h3
    _ ≤ inputLawFix n k F e t (E ∩ {x | (x e).1 = t}) +
          inputLawFix n k F e t (E \ {x | (x e).1 = t}) := measure_le_inter_add_diff _ _ _
    _ ≤ inputLawFix n k F e t {x | (x e).1 ≤ stopTime D x} + 0 := by
        exact add_le_add (measure_mono h2) (by rw [← h4]; exact measure_mono (Set.diff_subset_compl _ _))
    _ = _ := add_zero _

end CCProphetSec


open CCProphetSec in
theorem solution (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (n k : ℕ)
    (F : Fin n → MeasureTheory.Measure ℝ≥0) [∀ i, MeasureTheory.IsProbabilityMeasure (F i)]
    (e : Fin n × Fin k) (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    inputLaw n k F {x | t ≤ stopTime (timeRule τ (fun _ => 1)) x} ≤
      inputLawFix n k F e t {x | (x e).1 ≤ stopTime (timeRule τ (fun _ => 1)) x} :=
  obs21_main τ hτ n k F e t ht

