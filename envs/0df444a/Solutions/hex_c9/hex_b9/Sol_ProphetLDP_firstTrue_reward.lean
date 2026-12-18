-- Prove2me | solution 1 for ProphetLDP.firstTrue_reward
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:21.281115+00:00
-- url     : https://prove2.me/submissions/32411c33-e822-4544-a801-d310fe38cb6c

import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal
private abbrev Pair := ℝ≥0 × Bool

private def pay : {n : ℕ} → (Fin n → Pair) → ℝ≥0∞
  | 0, _ => 0
  | _+1, ω => if (ω 0).2 then (ω 0).1 else pay (fun j => ω j.succ)

private lemma pay_meas (n : ℕ) : Measurable (@pay n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun ω : Fin (n+1) → Pair => if (ω 0).2 then ((ω 0).1 : ℝ≥0∞) else pay (fun j => ω j.succ))
    apply Measurable.ite
    · exact (measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton true)
    · exact measurable_coe_nnreal_ennreal.comp (measurable_fst.comp (measurable_pi_apply 0))
    · exact ih.comp (measurable_pi_lambda _ fun j => measurable_pi_apply j.succ)

private lemma hit_iff {n : ℕ} (ω : Fin n → Pair) (i : Fin n) :
    firstTrue (fun j (ω : Fin n → Pair) => (ω j).2) ω = ↑i ↔
    (ω i).2 = true ∧ ∀ j < i, (ω j).2 = false := by
  unfold firstTrue
  constructor
  · intro h
    refine ⟨(Finset.mem_filter.mp (Finset.mem_of_min h)).2, ?_⟩
    intro j hj
    simpa using Finset.notMem_of_lt_min hj h
  · rintro ⟨hi,hj⟩
    apply le_antisymm
    · exact Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    · apply Finset.le_min
      intro j h'
      apply WithTop.coe_le_coe.mpr
      by_contra! hlt
      have := (Finset.mem_filter.mp h').2
      simp [hj j hlt] at this

private lemma stopped_pay {n : ℕ} (ω : Fin n → Pair) :
    stopped (fun i (ω : Fin n → Pair) => (ω i).1)
      (firstTrue (fun i ω => (ω i).2)) ω = pay ω := by
  unfold stopped
  simp only [hit_iff]
  induction n with
  | zero => simp [pay]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [pay]
    by_cases h : (ω 0).2 = true
    · simp [h, Fin.forall_fin_succ]
    · have hf : (ω 0).2 = false := by simpa using h
      simpa [h, hf, Fin.forall_fin_succ] using ih (fun j => ω j.succ)

private lemma pay_integral {n : ℕ} (μ : Fin n → Measure Pair) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℕ → ℝ≥0∞) (hend : v n = 0)
    (hstep : ∀ i : Fin n, (∫⁻ p, if p.2 then (p.1 : ℝ≥0∞) else v (i.val+1) ∂μ i) = v i.val) :
    (∫⁻ ω, pay ω ∂Measure.pi μ) = v 0 := by
  induction n generalizing v with
  | zero => simp [pay, hend]
  | succ n ih =>
    let ν : Fin n → Measure Pair := fun i => μ i.succ
    haveI (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    have ht : (∫⁻ ω, pay ω ∂Measure.pi ν) = v 1 := ih ν (fun j => v (j+1)) hend fun i => hstep i.succ
    let f : Pair × (Fin n → Pair) → ℝ≥0∞ := fun p => if p.1.2 then p.1.1 else pay p.2
    have hm : Measurable f := by
      apply Measurable.ite (measurable_snd.comp measurable_fst (measurableSet_singleton true))
      · exact measurable_coe_nnreal_ennreal.comp (measurable_fst.comp measurable_fst)
      · exact (pay_meas n).comp measurable_snd
    calc
      _ = ∫⁻ p, f p ∂(μ 0).prod (Measure.pi ν) := by
        have he := (measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv f
        simp [f, pay, ν, MeasurableEquiv.piFinSuccAbove, Fin.zero_succAbove] at he ⊢
        convert! he.symm using 1
      _ = _ := by
        rw [lintegral_prod f hm.aemeasurable]
        apply Eq.trans _ (hstep 0)
        apply lintegral_congr
        intro p
        cases h : p.2 <;> simp [f,h,ht]
private lemma markovR (ε : ℝ) (F : Measure ℝ≥0) (w : ℝ≥0∞) : IsMarkovKernel (R ε F w) := by
  have hb (p : ℝ≥0∞) (hp : p ≤ 1) : IsProbabilityMeasure (bern p) := by
    constructor
    simp [bern, add_tsub_cancel_of_le hp]
  unfold R
  split
  · unfold rr
    have h (x : ℝ) (hx : x ≤ 1+Real.exp ε) :
        IsProbabilityMeasure (bern (ENNReal.ofReal (x/(1+Real.exp ε)))) :=
      hb _ (by simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by positivity : 0 < 1 + Real.exp ε)).mpr hx))
    haveI := h (Real.exp ε) (by linarith)
    haveI := h 1 (by linarith [Real.exp_pos ε])
    infer_instance
  · split <;> infer_instance

private lemma step_pay (ε : ℝ) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0∞) :
    (∫⁻ x, ∫⁻ b : Bool, if b then (x : ℝ≥0∞) else w ∂(R ε F w x) ∂F) =
    max (max (mean F) w) (∫⁻ x, phi ε x w ∂F) := by
  haveI : IsProbabilityMeasure F := hF.1
  unfold R
  split
  next h =>
    rw [max_eq_right h]
    apply lintegral_congr
    intro x
    have he := Real.exp_pos ε
    let p := Real.exp ε / (1 + Real.exp ε)
    let q := 1 / (1 + Real.exp ε)
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hpq : p + q = 1 := by dsimp [p,q]; field_simp; ring
    have hsum : ENNReal.ofReal p + ENNReal.ofReal q = 1 := by rw [← ENNReal.ofReal_add hp hq, hpq]; simp
    have hc₁ : 1 - ENNReal.ofReal p = ENNReal.ofReal q := by rw [← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have hc₂ : 1 - ENNReal.ofReal q = ENNReal.ofReal p := by rw [← hsum, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    simp only [p,q,one_div] at hc₁ hc₂
    unfold rr phi
    simp only [Kernel.piecewise_apply, Set.mem_setOf_eq]
    by_cases h : w ≤ (x : ℝ≥0∞)
    · simp [h, Kernel.const_apply, bern, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, hc₁]
    · have hx := le_of_not_ge h
      simp [h, hx, Kernel.const_apply, bern, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, hc₂, add_comm]
  next h =>
    split
    next h' =>
      have h1 := (le_max_left _ _).trans h'.le
      have h2 := (le_max_right _ _).trans h'.le
      rw [max_eq_left h1, max_eq_left h2]
      simp [Kernel.const_apply, mean]
    next h' =>
      push_neg at h h'
      have hm : mean F ≤ w := by grind
      have hφ : (∫⁻ x, phi ε x w ∂F) ≤ w := by grind
      simp [Kernel.const_apply, max_eq_right hm, max_eq_left hφ]

theorem solution (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F) :
    let Qs : Fin n → Kernel ℝ≥0 Bool := fun i => R ε (F i) (Wseq ε F (i.val + 1))
    let τs : (Fin n → ℝ≥0 × Bool) → WithTop (Fin n) := firstTrue (fun i ω => (ω i).2)
    stopValue F Qs τs = Wseq ε F 0 := by
  dsimp only
  let Q := fun i : Fin n => R ε (F i) (Wseq ε F (i.val+1))
  haveI (i : Fin n) : IsProbabilityMeasure (F i) := (hF i).1
  haveI (i : Fin n) : IsMarkovKernel (Q i) := markovR _ _ _
  unfold stopValue runLaw
  simp_rw [stopped_pay]
  apply pay_integral (fun i => F i ⊗ₘ Q i) (Wseq ε F) (by rw [Wseq]; simp)
  intro i
  let w := Wseq ε F (i.val+1)
  have hm : Measurable (fun p : Pair => if p.2 then (p.1 : ℝ≥0∞) else w) :=
    Measurable.ite (measurable_snd (measurableSet_singleton true))
      (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const
  rw [Measure.lintegral_compProd hm]
  exact (step_pay ε (F i) (hF i) w).trans (by conv_rhs => rw [Wseq, dif_pos i.isLt])
