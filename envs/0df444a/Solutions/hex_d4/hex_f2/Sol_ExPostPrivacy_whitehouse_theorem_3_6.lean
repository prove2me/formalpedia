-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_theorem_3_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:30:13.592846+00:00
-- url     : https://prove2.me/submissions/0a2e4414-3ad5-480e-a64b-6f5c7050a137
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_54.hex_84.Thm_ExPostPrivacy_whitehouse_theorem_3_4
import Theorems.hex_bd.hex_ea.Thm_ExPostPrivacy_whitehouse_lemma_A_2
import Theorems.hex_38.hex_20.Thm_ExPostPrivacy_whitehouse_lemma_A_3
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem sample_meas {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} {μ : Measure Ω} (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) : Measurable (sample T B a) := by
  have aux : ∀ n, Measurable (fun w => collected T (fun t => a + B t w) n) := by
    intro n
    induction n with
    | zero => simp [collected, measurable_const]
    | succ n ih =>
      let C := fun w => collected T (fun t => a + B t w) n
      have hZ : Measurable (fun w => a + B (T.time n (C w)) w) :=
        measurable_const.add (hB.2.1.comp (((T.meas n).comp ih).prodMk measurable_id))
      apply measurable_pi_lambda
      intro i
      by_cases h : i = n
      · subst i
        simpa only [collected, Function.update_self] using hZ
      · simp only [collected, Function.update_of_ne h]
        exact (measurable_pi_apply i).comp ih
  exact measurable_pi_lambda _ (fun n => (measurable_pi_apply n).comp (aux (n+1)))

private theorem clip_meas {d : ℕ} (n : ℕ) : Measurable (clip (Y := Vec d) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (min i n)

private theorem log_cross {Y : Type} [MeasurableSpace Y] {P Q : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hac : P ≪ Q) :
    ∀ᵐ y ∂P, ∀ c : ℝ, Q.rnDeriv P y ≤ ENNReal.ofReal (Real.exp (-c)) →
      c ≤ logRatio P Q y := by
  filter_upwards [Measure.inv_rnDeriv hac, Measure.rnDeriv_pos hac,
    hac.ae_le (P.rnDeriv_lt_top Q)] with y h hpos hfin
  intro c hc
  rw [← h, Pi.inv_apply, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos c),
    ENNReal.inv_le_inv] at hc
  apply (Real.le_log_iff_exp_le (ENNReal.toReal_pos hpos.ne' hfin.ne)).2
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos c).le] using ENNReal.toReal_mono hfin.ne hc

private def constStop {d : ℕ} (n : ℕ) : Stop d :=
  ⟨fun _ => n, measurable_const, fun _ _ _ _ => Iff.rfl⟩

private theorem prefix_cross {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} {μ : Measure Ω} (hB : VectorBM B μ) (T : Clock d)
    (a b : Vec d) (D : ℝ) (hD : Real.sqrt (square (a-b)) ≤ D) (n : ℕ) :
    let P := sequenceLaw T B μ a
    let Q := sequenceLaw T B μ b
    ∀ᵐ w ∂μ, let z := sample T B a w
             let t := T.time n z
             ∀ c : ℝ, (Q.map (clip n)).rnDeriv (P.map (clip n)) (clip n z) ≤
               ENNReal.ofReal (Real.exp (-c)) →
             c ≤ D^2 / (2*(t : ℝ)) + D/(t : ℝ) * max (along (a-b) (B t w)) 0 := by
  let s : Stop d := constStop n
  have : IsProbabilityMeasure μ := hB.1
  have hs : Measurable s.observe :=
    measurable_const.prodMk (clip_meas n)
  have hp (u : Vec d) : IsProbabilityMeasure (sequenceLaw T B μ u) :=
    Measure.isProbabilityMeasure_map (sample_meas hB T u).aemeasurable
  have hr (u : Vec d) : IsProbabilityMeasure (stopped T B μ s u) :=
    Measure.isProbabilityMeasure_map hs.aemeasurable
  have h := whitehouse_theorem_3_4 B μ hB T s a b D hD
  have ht := ae_of_ae_map (sample_meas hB T a).aemeasurable
    (ae_of_ae_map hs.aemeasurable (log_cross h.1))
  let P := sequenceLaw T B μ a
  let Q := sequenceLaw T B μ b
  have he : ∀ᵐ z ∂P, (Q.map s.observe).rnDeriv (P.map s.observe) (s.observe z) =
      (Q.map (clip n)).rnDeriv (P.map (clip n)) (clip n z) := by
    have hi : MeasurableEmbedding (fun z : Trace d => (n, z)) :=
      measurableEmbedding_prodMk_left n
    have e := hi.rnDeriv_map (Q.map (clip n)) (P.map (clip n))
    rw [Measure.map_map hi.measurable (clip_meas n),
      Measure.map_map hi.measurable (clip_meas n)] at e
    exact ae_of_ae_map (clip_meas n).aemeasurable e
  filter_upwards [h.2.2.2, ht, ae_of_ae_map (sample_meas hB T a).aemeasurable he]
    with w hw ht' he'
  dsimp only
  intro c hc
  have hlast := (ht' c (he'.trans_le hc)).trans hw.2
  have htme : T.time n (clip n (sample T B a w)) = T.time n (sample T B a w) :=
    T.past n _ _ fun i hi => by simp [clip, min_eq_left hi.le]
  simpa only [s, constStop, Stop.observe, htme] using hlast


theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (a b : Vec d) (D γ β p q : ℝ) (hD : 0 < D) (hf : square (a-b) ≤ D^2)
    (hg : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hp : 0 < p) (hq : 0 < q) (hpq : 2*p*q = Real.log (1/β)) :
    let P := sequenceLaw T B μ a
    let Q := sequenceLaw T B μ b
    Boundary T P Q (envelope D γ β) β ∧ Boundary T P Q (line D p q) β := by

  have : IsProbabilityMeasure μ := hB.1
  have hs : Real.sqrt (square (a-b)) ≤ D := (Real.sqrt_le_iff).2 ⟨hD.le, hf⟩
  let W := fun t w => along (a-b) (B t w)
  have hW : a ≠ b → IsBrownianReal W μ :=
    (whitehouse_theorem_3_4 B μ hB T (constStop 0) a b D hs).2.2.1
  have transfer (u : ℝ → ℝ) (hu : ∀ t, 0 < t → 0 < u t) (ψ : ℝ → ℝ) (hm : Measurable ψ) 
      (hψ : ∀ t, 0 < t → ψ t = D^2 / (2*t) + D/t * u t)
      (hcross : IsBrownianReal W μ →
        μ {w | ∃ t : ℝ≥0, u t ≤ W t w} ≤ ENNReal.ofReal β) :
      Boundary T (sequenceLaw T B μ a) (sequenceLaw T B μ b)
        ψ β := by
    have hevent : μ {w | ∃ t : ℝ≥0, 0 < t ∧ u t ≤ W t w} ≤ ENNReal.ofReal β := by
      by_cases heq : a = b
      · subst b
        have hempty : {w | ∃ t : ℝ≥0, 0 < t ∧ u t ≤ W t w} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro w ⟨t, ht, h⟩
          have hh := hu t (NNReal.coe_pos.mpr ht)
          exact hh.not_ge (by simpa [W, along] using h)
        simp [hempty]
      · exact le_trans (measure_mono (by
          rintro w ⟨t, _, h⟩
          exact ⟨t,h⟩)) (hcross (hW heq))
    unfold Boundary sequenceLaw
    rw [Measure.map_apply (sample_meas hB T a)]
    · apply le_trans _ hevent
      apply measure_mono_ae
      filter_upwards [ae_all_iff.mpr (prefix_cross hB T a b D hs)] with w hw
      rintro ⟨n, hn⟩
      let t := T.time n (sample T B a w)
      have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (T.pos _ _)
      refine ⟨t, T.pos _ _, ?_⟩
      have h := hw n (ψ t) hn
      rw [hψ _ ht] at h
      have hle : u t ≤ max (W t w) 0 :=
        le_of_mul_le_mul_left (le_of_add_le_add_left h) (div_pos hD ht)
      exact (le_max_iff.mp hle).resolve_right (hu _ ht).not_ge
    · rw [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro n
      apply measurableSet_le
      · exact (Measure.measurable_rnDeriv _ _).comp (clip_meas n)
      · have ht := (T.meas n).coe_nnreal_real
        exact (hm.comp ht).neg.exp.ennreal_ofReal
  constructor
  · refine transfer (fun t => mix t γ β) ?_ (envelope D γ β) ?_ (fun _ _ => rfl) ?_
    · intro t ht
      have hx : 1 < (t+γ)/(γ*β^2) := by
        rw [one_lt_div (by positivity)]
        have hβ : β^2 < 1 := by nlinarith
        nlinarith
      exact Real.sqrt_pos.mpr (mul_pos (add_pos ht hg) (Real.log_pos hx))
    · unfold envelope mix
      fun_prop
    · intro hw
      exact (whitehouse_lemma_A_3 μ W hw β hb hb' γ hg).1
  · refine transfer (fun t => p*t+q) ?_ (line D p q) ?_ ?_ ?_
    · intro t ht
      positivity
    · unfold line
      fun_prop
    · intro t ht
      unfold line
      field_simp <;> ring
    · intro hw
      apply le_of_eq
      apply whitehouse_lemma_A_2 μ W hw β hb hb' p q hp hq
      rw [hpq, Real.exp_neg, Real.exp_log (by positivity)]
      simp
