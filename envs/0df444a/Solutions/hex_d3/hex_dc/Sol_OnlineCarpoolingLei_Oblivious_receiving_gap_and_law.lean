-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.receiving_gap_and_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:50:30.312609+00:00
-- url     : https://prove2.me/submissions/a8d13b26-7d03-4e49-8a7f-4352d444755d

import Mathlib
import Definitions.hex_c6.hex_af.Def_OnlineCarpoolingLei_Oblivious_Algorithm
import Theorems.hex_91.hex_31.Thm_OnlineCarpoolingLei_Oblivious_admissible_selections
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace A34
theorem lawSeq_congr {n : ℕ} (E E' : ℕ → Edge n) (t : ℕ) (h : ∀ i < t, E i = E' i) :
    lawSeq E t = lawSeq E' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h t (by omega)
    simp only [lawSeq, h2]
    generalize lawSeq E t = a at h1 ⊢
    subst h1; rfl
theorem selProb_congr {n : ℕ} (E E' : ℕ → Edge n) (t : ℕ) (h : ∀ i ≤ t, E i = E' i) :
    selProb E t = selProb E' t := by
  have h1 := lawSeq_congr E E' t (fun i hi => h i hi.le)
  have h2 := h t le_rfl
  funext x
  simp only [selProb, h2]
  generalize lawSeq E t = a at h1 ⊢
  subst h1; rfl
theorem paperDisc_congr {n : ℕ} (E E' : ℕ → Edge n) (u u' : ℕ → ℝ) (t : ℕ)
    (h : ∀ i < t, E i = E' i) (hu : ∀ i < t, u i = u' i) :
    paperDisc E u t = paperDisc E' u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (fun i hi => h i (by omega)) (fun i hi => hu i (by omega))
    have h2 := selProb_congr E E' t (fun i hi => h i (by omega))
    have h3 := h t (by omega)
    have h4 := hu t (by omega)
    simp only [paperDisc, h1, h2, h3, h4]
theorem extendPrefix_apply {α : Type*} {t : ℕ} (f : ℕ → α) (i : ℕ) (hi : i < t + 1) :
    extendPrefix (fun j : Fin (t + 1) => f j.1) i = f i := by
  simp [extendPrefix, hi]
theorem signs_eq {n : ℕ} (E : ℕ → Edge n) (u : ℕ → ℝ) (t : ℕ) :
    (paperAlg n).signs E u t =
      if u t < selProb E t (fun i => (paperDisc E u t i : ℝ)) then 1 else -1 := by
  have hE : ∀ i ≤ t, extendPrefix (fun j : Fin (t + 1) => E j.1) i = E i :=
    fun i hi => extendPrefix_apply E i (by omega)
  have hu : ∀ i < t, extendPrefix (fun j : Fin (t + 1) => u j.1) i = u i :=
    fun i hi => extendPrefix_apply u i (by omega)
  have h1 := selProb_congr _ _ t hE
  have h2 := paperDisc_congr _ E _ u t (fun i hi => hE i hi.le) hu
  simp only [OnlineAlgorithm.signs, paperAlg, h1, h2, Fin.val_last, decide_eq_true_eq]
theorem disc_eq {n : ℕ} (E : ℕ → Edge n) (u : ℕ → ℝ) :
    (paperAlg n).disc E u = paperDisc E u := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [OnlineAlgorithm.disc, traj] at ih ⊢
    rw [ih, signs_eq]
    rfl
theorem paperDisc_measurable {n : ℕ} (E : ℕ → Edge n) (t : ℕ) :
    Measurable (fun w : ℕ → ℝ => paperDisc E w t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hset : MeasurableSet {w : ℕ → ℝ |
        w t < selProb E t (fun i => (paperDisc E w t i : ℝ))} :=
      measurableSet_lt (measurable_pi_apply t)
        ((Measurable.of_discrete (f := fun d : Fin n → ℤ => selProb E t (fun i => (d i : ℝ)))).comp ih)
    have : (fun w : ℕ → ℝ => paperDisc E w (t + 1)) = fun w =>
        if w t < selProb E t (fun i => (paperDisc E w t i : ℝ)) then
          paperDisc E w t + (1 : ℤ) • (E t).vecZ else paperDisc E w t + (-1 : ℤ) • (E t).vecZ := by
      funext w
      simp only [paperDisc]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite hset
      ((Measurable.of_discrete (f := fun d : Fin n → ℤ => d + (1 : ℤ) • (E t).vecZ)).comp ih)
      ((Measurable.of_discrete (f := fun d : Fin n → ℤ => d + (-1 : ℤ) • (E t).vecZ)).comp ih)
theorem paperAlg_measurable' (n : ℕ) : (paperAlg n).IsMeasurable := by
  intro t E
  have hext : Measurable (fun u : Fin (t + 1) → ℝ => extendPrefix u) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i < t + 1
    · simp only [extendPrefix, hi, dite_true]; exact measurable_pi_apply _
    · simp only [extendPrefix, hi, dite_false]; exact measurable_pi_apply _
  have hd := (paperDisc_measurable (extendPrefix E) t).comp hext
  apply measurable_to_bool
  have : (paperAlg n).sign t E ⁻¹' {true} = {u | u (Fin.last t) <
      selProb (extendPrefix E) t (fun i => (paperDisc (extendPrefix E) (extendPrefix u) t i : ℝ))} := by
    ext u; simp [paperAlg]
  rw [this]
  exact measurableSet_lt (measurable_pi_apply _)
    ((Measurable.of_discrete (f := fun d : Fin n → ℤ => selProb (extendPrefix E) t
      (fun i => (d i : ℝ)))).comp hd)
end A34
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace A34
theorem lawInt_eq_sum {n : ℕ} (ν : (Fin n → ℝ) →₀ ℝ) (f : (Fin n → ℝ) → ℝ) :
    lawInt ν f = ν.sum (fun x w => w * f x) := rfl
theorem lawInt_pushSel {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) (p : μ.support → ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    lawInt (pushSel μ e p) f = ∑ x : μ.support,
      (μ x.1 * p x * f (x.1 + e.vecR) + μ x.1 * (1 - p x) * f (x.1 - e.vecR)) := by
  rw [lawInt_eq_sum, pushSel, ← Finsupp.sum_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
theorem pushSel_apply {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) (p : μ.support → ℝ)
    (z : Fin n → ℝ) :
    pushSel μ e p z = ∑ x : μ.support,
      (Finsupp.single (x.1 + e.vecR) (μ x.1 * p x) z +
        Finsupp.single (x.1 - e.vecR) (μ x.1 * (1 - p x)) z) := by
  rw [pushSel, Finsupp.finsetSum_apply]
  rfl
theorem forced_sub {n : ℕ} (e : Edge n) (x : Fin n → ℝ) : forced e x ⊆ Set.Icc 0 1 := by
  unfold forced
  split_ifs
  · intro y hy; rw [Set.mem_singleton_iff.mp hy]; simp
  · intro y hy; rw [Set.mem_singleton_iff.mp hy]; simp
  · exact le_rfl
theorem selBox_Icc {n : ℕ} {μ : (Fin n → ℝ) →₀ ℝ} {e : Edge n} {p : μ.support → ℝ}
    (hp : p ∈ selBox μ e) (x : μ.support) : 0 ≤ p x ∧ p x ≤ 1 :=
  forced_sub e x.1 (hp x)
theorem pushSel_nonneg {n : ℕ} {μ : (Fin n → ℝ) →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) {e : Edge n}
    {p : μ.support → ℝ} (hp : p ∈ selBox μ e) (z : Fin n → ℝ) : 0 ≤ pushSel μ e p z := by
  rw [pushSel_apply]
  apply Finset.sum_nonneg
  intro x _
  have h := selBox_Icc hp x
  have h1 : 0 ≤ μ x.1 * p x := mul_nonneg (hμ _) h.1
  have h2 : 0 ≤ μ x.1 * (1 - p x) := mul_nonneg (hμ _) (by linarith)
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> linarith
theorem pushSel_ge {n : ℕ} {μ : (Fin n → ℝ) →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) {e : Edge n}
    {p : μ.support → ℝ} (hp : p ∈ selBox μ e) (x : μ.support) :
    μ x.1 * p x ≤ pushSel μ e p (x.1 + e.vecR) ∧
      μ x.1 * (1 - p x) ≤ pushSel μ e p (x.1 - e.vecR) := by
  have hterm : ∀ (y : μ.support) (z : Fin n → ℝ), 0 ≤ Finsupp.single (y.1 + e.vecR) (μ y.1 * p y) z +
        Finsupp.single (y.1 - e.vecR) (μ y.1 * (1 - p y)) z := by
    intro y z
    have h := selBox_Icc hp y
    have h1 : 0 ≤ μ y.1 * p y := mul_nonneg (hμ _) h.1
    have h2 : 0 ≤ μ y.1 * (1 - p y) := mul_nonneg (hμ _) (by linarith)
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> linarith
  have h := selBox_Icc hp x
  have h1 : 0 ≤ μ x.1 * p x := mul_nonneg (hμ _) h.1
  have h2 : 0 ≤ μ x.1 * (1 - p x) := mul_nonneg (hμ _) (by linarith)
  constructor
  · rw [pushSel_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => hterm y _) (Finset.mem_univ x))
    rw [Finsupp.single_apply, Finsupp.single_apply, if_pos rfl]
    split_ifs <;> linarith
  · rw [pushSel_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => hterm y _) (Finset.mem_univ x))
    rw [Finsupp.single_apply, Finsupp.single_apply, if_pos rfl]
    split_ifs <;> linarith
theorem sum_support_eq_lawInt {n : ℕ} (ν : (Fin n → ℝ) →₀ ℝ) :
    ∑ x ∈ ν.support, ν x = lawInt ν (fun _ => 1) := by
  simp [lawInt]
theorem pushSel_isFinProb {n : ℕ} {μ : (Fin n → ℝ) →₀ ℝ} (hμ : IsFinProb μ) {e : Edge n}
    {p : μ.support → ℝ} (hp : p ∈ selBox μ e) : IsFinProb (pushSel μ e p) := by
  refine ⟨pushSel_nonneg hμ.1 hp, ?_⟩
  rw [sum_support_eq_lawInt, lawInt_pushSel]
  have : ∀ x : μ.support, μ x.1 * p x * 1 + μ x.1 * (1 - p x) * 1 = μ x.1 := fun x => by ring
  simp only [this]
  rw [Finset.sum_coe_sort μ.support (fun x => μ x)]
  exact hμ.2
theorem gamma_neg (n : ℕ) : MeasurePreserving (fun x : Fin n → ℝ => -x) (gamma n) (gamma n) := by
  have := measurePreserving_pi (fun _ : Fin n => gaussianReal 0 50) (fun _ => gaussianReal 0 50)
    (f := fun _ (y : ℝ) => -y)
    (fun _ => ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩)
  exact this
theorem cx_base (n : ℕ) : CxLeGamma (Finsupp.single (0 : Fin n → ℝ) (1 : ℝ)) := by
  intro f hf
  have hl : lawInt (Finsupp.single (0 : Fin n → ℝ) (1 : ℝ)) f = f 0 := by
    simp [lawInt]
  rw [hl]
  have hmp := gamma_neg n
  have hemb : MeasurableEmbedding (fun x : Fin n → ℝ => -x) :=
    (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding
  have hint2 : Integrable (fun x => f (-x)) (gamma n) :=
    (hmp.integrable_comp_emb hemb).mpr hf.2.2
  have heq : ∫ x, f (-x) ∂gamma n = ∫ x, f x ∂gamma n := hmp.integral_comp hemb f
  have hpt : ∀ x, f 0 ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f (-x) := by
    intro x
    have := hf.2.1.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using this
  have : IsProbabilityMeasure (gamma n) := by unfold gamma; infer_instance
  calc f 0 = ∫ _x, f 0 ∂gamma n := by simp
    _ ≤ ∫ x, ((1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f (-x)) ∂gamma n :=
        integral_mono (integrable_const _) ((hf.2.2.const_mul _).add (hint2.const_mul _)) hpt
    _ = ∫ x, f x ∂gamma n := by
        rw [integral_add (hf.2.2.const_mul _) (hint2.const_mul _), integral_const_mul,
          integral_const_mul, heq]; ring
theorem selObj_continuous {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) : Continuous (selObj μ) := by
  unfold selObj; fun_prop
theorem optSel_admissible {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) (hμ : IsFinProb μ)
    (hdom : CxLeGamma μ) : optSel μ e ∈ admissible μ e := by
  obtain ⟨hne, hc, -, -⟩ := admissible_selections e μ hμ hdom
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne (selObj_continuous μ).continuousOn
  have h : ∃ p ∈ admissible μ e, ∀ q ∈ admissible μ e, selObj μ p ≤ selObj μ q :=
    ⟨p, hp, fun q hq => hmin hq⟩
  simp only [optSel, dif_pos h]
  exact h.choose_spec.1
theorem lawSeq_inv {n : ℕ} (E : ℕ → Edge n) (t : ℕ) :
    IsFinProb (lawSeq E t) ∧ CxLeGamma (lawSeq E t) := by
  induction t with
  | zero =>
    refine ⟨⟨fun x => ?_, ?_⟩, cx_base n⟩
    · simp only [lawSeq, Finsupp.single_apply]; split_ifs <;> norm_num
    · simp [lawSeq]
  | succ t ih =>
    have h := optSel_admissible (lawSeq E t) (E t) ih.1 ih.2
    exact ⟨pushSel_isFinProb ih.1 h.1, h.2⟩
theorem optSel_mem {n : ℕ} (E : ℕ → Edge n) (t : ℕ) :
    optSel (lawSeq E t) (E t) ∈ admissible (lawSeq E t) (E t) :=
  optSel_admissible _ _ (lawSeq_inv E t).1 (lawSeq_inv E t).2
end A34
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace A34
theorem cast_step {n : ℕ} (d : Fin n → ℤ) (c : ℤ) (e : Edge n) :
    (fun i => ((d + c • e.vecZ) i : ℝ)) = (fun i => (d i : ℝ)) + (c : ℝ) • e.vecR := by
  funext i; simp [Edge.vecR]
theorem selProb_eq {n : ℕ} (E : ℕ → Edge n) (t : ℕ) (x : Fin n → ℝ) (hx : x ∈ (lawSeq E t).support) :
    selProb E t x = optSel (lawSeq E t) (E t) ⟨x, hx⟩ := by
  simp [selProb, evalSel, hx]
theorem paperDisc_mem {n : ℕ} (E : ℕ → Edge n) (u : ℕ → ℝ) (hu : ∀ t, u t ∈ Set.Ico (0 : ℝ) 1)
    (t : ℕ) : (fun i => (paperDisc E u t i : ℝ)) ∈ (lawSeq E t).support := by
  induction t with
  | zero =>
    have : (fun i => (paperDisc E u 0 i : ℝ)) = 0 := by funext i; simp [paperDisc]
    rw [this]; simp [lawSeq]
  | succ t ih =>
    set x := (fun i => (paperDisc E u t i : ℝ)) with hxdef
    have hinv := lawSeq_inv E t
    have hadm := optSel_mem E t
    have hge := pushSel_ge hinv.1.1 hadm.1 ⟨x, ih⟩
    have hpos : 0 < lawSeq E t x := lt_of_le_of_ne (hinv.1.1 x) (Ne.symm (Finsupp.mem_support_iff.mp ih))
    have hsp := selProb_eq E t x ih
    have hut := hu t
    rw [Finsupp.mem_support_iff]
    show pushSel (lawSeq E t) (E t) (optSel (lawSeq E t) (E t)) _ ≠ 0
    simp only [paperDisc]
    split_ifs with hlt
    · rw [cast_step]
      rw [← hxdef]
      have : (((1 : ℤ) : ℝ) • (E t).vecR) = (E t).vecR := by simp
      rw [this]
      rw [hsp] at hlt
      have : 0 < lawSeq E t x * optSel (lawSeq E t) (E t) ⟨x, ih⟩ :=
        mul_pos hpos (by linarith [hut.1])
      exact ne_of_gt (lt_of_lt_of_le this hge.1)
    · rw [cast_step]
      rw [← hxdef]
      have : x + (((-1 : ℤ) : ℝ) • (E t).vecR) = x - (E t).vecR := by
        simp [sub_eq_add_neg]
      rw [this]
      rw [hsp] at hlt
      push Not at hlt
      have : 0 < lawSeq E t x * (1 - optSel (lawSeq E t) (E t) ⟨x, ih⟩) :=
        mul_pos hpos (by linarith [hut.2])
      exact ne_of_gt (lt_of_lt_of_le this hge.2)
theorem vecZ_u {n : ℕ} (e : Edge n) : e.vecZ e.u = 1 := by
  simp [Edge.vecZ, e.ne]
theorem vecZ_v {n : ℕ} (e : Edge n) : e.vecZ e.v = -1 := by
  simp [Edge.vecZ, e.ne.symm]
theorem ip_vecR {n : ℕ} (d : Fin n → ℤ) (e : Edge n) :
    ip (fun i => (d i : ℝ)) e.vecR = ((d e.u - d e.v : ℤ) : ℝ) := by
  simp [ip, Edge.vecR, Edge.vecZ, mul_sub, Finset.sum_sub_distrib]
theorem gap_clause {n : ℕ} (E : ℕ → Edge n) (u : ℕ → ℝ) (hu : ∀ t, u t ∈ Set.Ico (0 : ℝ) 1)
    (T : ℕ) : GapAtMost E ((paperAlg n).signs E u) T 29 := by
  intro s _
  have hdisc := disc_eq E u
  simp only [OnlineAlgorithm.disc] at hdisc
  have hsig := signs_eq E u s
  set x := (fun i => (paperDisc E u s i : ℝ)) with hxdef
  have hmem := paperDisc_mem E u hu s
  have hsp := selProb_eq E s x hmem
  have hadm := optSel_mem E s
  have hforced := hadm.1 ⟨x, hmem⟩
  rw [← hsp] at hforced
  have hip := ip_vecR (paperDisc E u s) (E s)
  rw [← hxdef] at hip
  set L := paperDisc E u s (E s).u - paperDisc E u s (E s).v with hL
  have hstep : traj E ((paperAlg n).signs E u) (s + 1) =
      paperDisc E u s + (paperAlg n).signs E u s • (E s).vecZ := by
    rw [traj, hdisc]
  have hne := (E s).ne
  simp only [receiver, sender]
  rw [hstep, hsig]
  have hut := hu s
  split_ifs with h1 h2 h2
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, vecZ_u, vecZ_v]
    by_contra hc
    have : 27 < ip x (E s).vecR := by rw [hip]; push_cast; push Not at hc; exact_mod_cast (by omega : (27:ℤ) < L)
    simp only [forced, if_pos this, Set.mem_singleton_iff] at hforced
    rw [hforced] at h1; linarith [hut.1]
  · exact absurd rfl h2
  · norm_num at h2
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecZ_u, vecZ_v]
    by_contra hc
    have h3 : ip x (E s).vecR < -27 := by rw [hip]; push_cast; push Not at hc; exact_mod_cast (by omega : L < (-27:ℤ))
    have h4 : ¬ (27 < ip x (E s).vecR) := by linarith
    simp only [forced, if_neg h4, if_pos h3, Set.mem_singleton_iff] at hforced
    rw [hforced] at h1; exact h1 hut.2
end A34
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace A34
theorem toMeasure_apply {n : ℕ} (ν : (Fin n → ℝ) →₀ ℝ) (hν : ∀ x, 0 ≤ ν x)
    (A : Set (Fin n → ℝ)) :
    toMeasure ν A = ENNReal.ofReal (lawInt ν (A.indicator 1)) := by
  rw [toMeasure, Measure.coe_finsetSum, Finset.sum_apply, lawInt,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul,
      ENNReal.ofReal_mul (hν z)]
    congr 1
    by_cases hz : z ∈ A <;> simp [hz]
  · intro z _
    apply mul_nonneg (hν z)
    by_cases hz : z ∈ A <;> simp [hz]
theorem lintegral_toMeasure {n : ℕ} (ν : (Fin n → ℝ) →₀ ℝ) (hν : ∀ x, 0 ≤ ν x)
    (g : (Fin n → ℝ) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂toMeasure ν = ENNReal.ofReal (lawInt ν g) := by
  rw [toMeasure, lintegral_finsetSum_measure, lawInt, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (hν z)]
  · intro z _; exact mul_nonneg (hν z) (hg z)
noncomputable abbrev unif : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
theorem unif_lt (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : unif {u | u < q} = ENNReal.ofReal q := by
  show volume.restrict (Set.Ico (0:ℝ) 1) (Set.Iio q) = _
  rw [Measure.restrict_apply measurableSet_Iio]
  have : {u : ℝ | u < q} ∩ Set.Ico 0 1 = Set.Ico 0 q := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [show {u : ℝ | u < q} = Set.Iio q from rfl] at this
  rw [this, Real.volume_Ico, sub_zero]
theorem unif_ge (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : unif {u | ¬ u < q} = ENNReal.ofReal (1 - q) := by
  have hm : MeasurableSet {u : ℝ | ¬ u < q} := (measurableSet_lt measurable_id measurable_const).compl
  show volume.restrict (Set.Ico (0:ℝ) 1) _ = _
  rw [Measure.restrict_apply hm]
  have : {u : ℝ | ¬ u < q} ∩ Set.Ico 0 1 = Set.Ico q 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico, not_lt]; constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [this, Real.volume_Ico]
noncomputable def stepMap {n : ℕ} (q : (Fin n → ℝ) → ℝ) (e : Edge n) :
    (Fin n → ℝ) × ℝ → (Fin n → ℝ) :=
  fun z => if z.2 < q z.1 then z.1 + e.vecR else z.1 - e.vecR
theorem stepMap_measurable {n : ℕ} (q : (Fin n → ℝ) → ℝ) (hq : Measurable q) (e : Edge n) :
    Measurable (stepMap q e) :=
  Measurable.ite (measurableSet_lt measurable_snd (hq.comp measurable_fst))
    (measurable_fst.add_const _) (measurable_fst.sub_const _)
theorem unif_step {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (e : Edge n) (A : Set (Fin n → ℝ)) :
    unif {u | (if u < q then x + e.vecR else x - e.vecR) ∈ A} =
      ENNReal.ofReal (q * A.indicator 1 (x + e.vecR) + (1 - q) * A.indicator 1 (x - e.vecR)) := by
  by_cases h1 : x + e.vecR ∈ A <;> by_cases h2 : x - e.vecR ∈ A
  · have : {u : ℝ | (if u < q then x + e.vecR else x - e.vecR) ∈ A} = Set.univ := by
      ext u; by_cases hu : u < q <;> simp [*] <;> linarith
    rw [this]; simp [h1, h2]
  · have : {u : ℝ | (if u < q then x + e.vecR else x - e.vecR) ∈ A} = {u | u < q} := by
      ext u; by_cases hu : u < q <;> simp [*] <;> linarith
    rw [this, unif_lt q hq]; simp [h1, h2]
  · have : {u : ℝ | (if u < q then x + e.vecR else x - e.vecR) ∈ A} = {u | ¬ u < q} := by
      ext u; by_cases hu : u < q <;> simp [*] <;> linarith
    rw [this, unif_ge q hq]; simp [h1, h2]
  · have : {u : ℝ | (if u < q then x + e.vecR else x - e.vecR) ∈ A} = ∅ := by
      ext u; by_cases hu : u < q <;> simp [*] <;> linarith
    rw [this]; simp [h1, h2]
theorem step_law {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (hμ : IsFinProb μ) (e : Edge n)
    (p : μ.support → ℝ) (hp : p ∈ selBox μ e) (q : (Fin n → ℝ) → ℝ) (hq : Measurable q)
    (hqp : ∀ x : μ.support, q x.1 = p x) :
    ((toMeasure μ).prod unif).map (stepMap q e) = toMeasure (pushSel μ e p) := by
  ext A hA
  rw [Measure.map_apply (stepMap_measurable q hq e) hA,
    Measure.prod_apply (stepMap_measurable q hq e hA),
    toMeasure_apply _ (pushSel_nonneg hμ.1 hp), lawInt_pushSel, toMeasure,
    lintegral_finsetSum_measure, ← Finset.sum_coe_sort μ.support, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hpx := selBox_Icc hp x
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [show (Prod.mk x.1 ⁻¹' (stepMap q e ⁻¹' A)) =
        {u | (if u < p x then x.1 + e.vecR else x.1 - e.vecR) ∈ A} from by
          ext u; simp [stepMap, hqp x]]
    rw [ unif_step x.1 (p x) hpx e A, ← ENNReal.ofReal_mul (hμ.1 _)]
    congr 1; ring
  · intro x _
    have hpx := selBox_Icc hp x
    have h1 : 0 ≤ A.indicator (1 : (Fin n → ℝ) → ℝ) (x.1 + e.vecR) := by
      by_cases h : x.1 + e.vecR ∈ A <;> simp [h]
    have h2 : 0 ≤ A.indicator (1 : (Fin n → ℝ) → ℝ) (x.1 - e.vecR) := by
      by_cases h : x.1 - e.vecR ∈ A <;> simp [h]
    have h3 := hμ.1 x.1
    have h4 : 0 ≤ 1 - p x := by linarith
    exact add_nonneg (mul_nonneg (mul_nonneg h3 hpx.1) h1) (mul_nonneg (mul_nonneg h3 h4) h2)
end A34
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace A34
theorem evalSel_measurable {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (p : μ.support → ℝ) :
    Measurable (evalSel μ p) := by
  have : evalSel μ p = fun x => ∑ y : μ.support, if x = y.1 then p y else 0 := by
    funext x
    by_cases hx : x ∈ μ.support
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp [evalSel, hx]
      · intro b _ hb
        rw [if_neg]; intro h; exact hb (Subtype.ext h.symm)
      · simp
    · simp only [evalSel, hx, dite_false]
      symm; apply Finset.sum_eq_zero; intro y _
      rw [if_neg]; intro h; apply hx; rw [h]; exact y.2
  rw [this]
  exact Finset.measurable_sum _ fun y _ =>
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
theorem selProb_measurable {n : ℕ} (E : ℕ → Edge n) (t : ℕ) : Measurable (selProb E t) :=
  evalSel_measurable _ _
theorem exp_ip_eq {n : ℕ} (θ x : Fin n → ℝ) : Real.exp (ip θ x) = ∏ i, Real.exp (θ i * x i) := by
  simp [ip, Real.exp_sum]
theorem exp_ip_cplus {n : ℕ} (θ : Fin n → ℝ) :
    IsCPlus (fun x => Real.exp (ip θ x)) ∧
      ∫ x, Real.exp (ip θ x) ∂gamma n = Real.exp (25 * sqNorm θ) := by
  have hfun : (fun x => Real.exp (ip θ x)) = fun x : Fin n → ℝ => ∏ i, Real.exp (θ i * x i) := by
    funext x; exact exp_ip_eq θ x
  have hint : Integrable (fun x => Real.exp (ip θ x)) (gamma n) := by
    rw [hfun]
    exact Integrable.fintype_prod (f := fun i y => Real.exp (θ i * y))
      (μ := fun _ => gaussianReal 0 50) (fun i => integrable_exp_mul_gaussianReal (θ i))
  refine ⟨⟨fun x => (Real.exp_pos _).le, ⟨convex_univ, ?_⟩, hint⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    have hlin : ip θ (a • x + b • y) = a * ip θ x + b * ip θ y := by
      simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only
    rw [hlin]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · rw [hfun, gamma, integral_fintype_prod_eq_prod (f := fun i y => Real.exp (θ i * y))]
    have h1 : ∀ i, ∫ y, Real.exp (θ i * y) ∂gaussianReal 0 50 = Real.exp (25 * θ i ^ 2) := by
      intro i
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 50)) (θ i)
      simp only [mgf, id] at this
      rw [this]; congr 1; push_cast; ring
    simp only [h1]
    rw [← Real.exp_sum, sqNorm, Finset.mul_sum]
theorem law_eq {n : ℕ} (E : ℕ → Edge n) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ) (hU : IsUniformTape P U) (t : ℕ) :
    P.map (fun ω => fun i => (paperDisc E (fun s => U s ω) t i : ℝ)) = toMeasure (lawSeq E t) := by
  have hXm : ∀ t, Measurable (fun ω => fun i => (paperDisc E (fun s => U s ω) t i : ℝ)) := by
    intro t
    exact (Measurable.of_discrete (f := fun d : Fin n → ℤ => fun i => (d i : ℝ))).comp
      ((paperDisc_measurable E t).comp (measurable_pi_lambda _ hU.1))
  induction t with
  | zero =>
    have : (fun ω => fun i => (paperDisc E (fun s => U s ω) 0 i : ℝ)) = fun _ => 0 := by
      funext ω i; simp [paperDisc]
    rw [this, Measure.map_const]
    simp [toMeasure, lawSeq]
  | succ t ih =>
    set X := fun ω => fun i => (paperDisc E (fun s => U s ω) t i : ℝ) with hX
    have hstepeq : (fun ω => fun i => (paperDisc E (fun s => U s ω) (t + 1) i : ℝ)) =
        stepMap (selProb E t) (E t) ∘ fun ω => (X ω, U t ω) := by
      funext ω
      simp only [Function.comp, stepMap, paperDisc, hX]
      split_ifs <;> rw [cast_step] <;> simp [sub_eq_add_neg]
    have hind := hU.2.1.indepFun_finset (Finset.range t) {t} (by simp) hU.1
    let ext : (Finset.range t → ℝ) → ℕ → ℝ := fun v s => if h : s ∈ Finset.range t then v ⟨s, h⟩ else 0
    have hext : Measurable ext := by
      apply measurable_pi_lambda
      intro s
      by_cases h : s ∈ Finset.range t
      · simp only [ext, h, dite_true]; exact measurable_pi_apply _
      · simp only [ext, h, dite_false]; exact measurable_const
    let φ : (Finset.range t → ℝ) → (Fin n → ℝ) := fun v i => (paperDisc E (ext v) t i : ℝ)
    have hφ : Measurable φ :=
      (Measurable.of_discrete (f := fun d : Fin n → ℤ => fun i => (d i : ℝ))).comp
        ((paperDisc_measurable E t).comp hext)
    let ψ : (({t} : Finset ℕ) → ℝ) → ℝ := fun v => v ⟨t, Finset.mem_singleton_self t⟩
    have hψ : Measurable ψ := measurable_pi_apply _
    have hind2 := hind.comp hφ hψ
    have h1 : φ ∘ (fun ω (i : Finset.range t) => U i ω) = X := by
      funext ω
      simp only [Function.comp, φ, hX]
      rw [paperDisc_congr E E (ext fun i : Finset.range t => U i ω) (fun s => U s ω) t
        (fun _ _ => rfl)]
      intro i hi
      simp only [ext, Finset.mem_range, hi, dite_true]
    have h2 : ψ ∘ (fun ω (i : ({t} : Finset ℕ)) => U i ω) = U t := by
      funext ω; rfl
    rw [h1, h2] at hind2
    have hpair := hind2.map_prod_eq_prod_map_map (hXm t).aemeasurable (hU.1 t).aemeasurable
    rw [hstepeq, ← Measure.map_map (stepMap_measurable _ (selProb_measurable E t) _)
      ((hXm t).prodMk (hU.1 t)), hpair, ih, hU.2.2 t]
    have hinv := lawSeq_inv E t
    have hadm := optSel_mem E t
    rw [step_law (lawSeq E t) hinv.1 (E t) _ hadm.1 (selProb E t) (selProb_measurable E t)
      (fun x => selProb_eq E t x.1 x.2)]
    rfl
end A34
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
theorem solution (n : ℕ) (hn : 2 ≤ n) (E : ℕ → Edge n) :
    (∀ u : ℕ → ℝ, (∀ t, u t ∈ Set.Ico (0 : ℝ) 1) →
      ∀ T : ℕ, GapAtMost E ((paperAlg n).signs E u) T 29) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : ℕ → Ω → ℝ), IsUniformTape P U →
      (∀ t : ℕ, P.map (fun ω => fun i => ((paperAlg n).disc E (fun s => U s ω) t i : ℝ)) =
          toMeasure (lawSeq E t)) ∧
      ∀ (t : ℕ) (θ : Fin n → ℝ),
        ∫⁻ ω, ENNReal.ofReal
            (Real.exp (ip θ (fun i => ((paperAlg n).disc E (fun s => U s ω) t i : ℝ)))) ∂P ≤
          ENNReal.ofReal (Real.exp (25 * sqNorm θ)) := by
  refine ⟨fun u hu T => A34.gap_clause E u hu T, ?_⟩
  intro Ω _ P _ U hU
  have hlaw : ∀ t : ℕ, P.map (fun ω => fun i => ((paperAlg n).disc E (fun s => U s ω) t i : ℝ)) =
      toMeasure (lawSeq E t) := by
    intro t
    simp only [A34.disc_eq]
    exact A34.law_eq E P U hU t
  refine ⟨hlaw, ?_⟩
  intro t θ
  have hXm : Measurable (fun ω => fun i => ((paperAlg n).disc E (fun s => U s ω) t i : ℝ)) := by
    simp only [A34.disc_eq]
    exact (Measurable.of_discrete (f := fun d : Fin n → ℤ => fun i => (d i : ℝ))).comp
      ((A34.paperDisc_measurable E t).comp (measurable_pi_lambda _ hU.1))
  have hip : Continuous (fun x : Fin n → ℝ => ip θ x) := by unfold ip; fun_prop
  have hfm : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (ip θ x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hip).measurable
  rw [← lintegral_map hfm hXm, hlaw t,
    A34.lintegral_toMeasure _ (A34.lawSeq_inv E t).1.1 _ (fun x => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have h := A34.exp_ip_cplus θ
  rw [← h.2]
  exact (A34.lawSeq_inv E t).2 _ h.1
