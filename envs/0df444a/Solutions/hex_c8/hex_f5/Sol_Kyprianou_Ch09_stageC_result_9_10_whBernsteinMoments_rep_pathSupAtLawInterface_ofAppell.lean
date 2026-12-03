-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T02:33:20.291469+00:00
-- url     : https://prove2.me/submissions/5bf34038-a2af-4ba7-8e37-40c5857fc0d4

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      AEMeasurable (Kyprianou.Ch09.B1.expMaximum X e) (P.prod ν) ∧
      (∀ᵐ pair ∂(P.prod ν), 0 ≤ Kyprianou.Ch09.B1.expMaximum X e pair) ∧
      IsProbabilityMeasure ((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)) ∧
      (P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e) (Set.Iio 0) = 0 := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  have hLevy : LevyFoundations.IsLevyProcess X P := hX.1
  have hstart : X 0 = fun _ => 0 := hLevy.start_zero
  -- Y ≥ 0 everywhere: 0 is always in the time set and X 0 = 0.
  have hnn : ∀ pair : Ω × E, 0 ≤ Kyprianou.Ch09.B1.expMaximum X e pair := by
    intro pair
    show 0 ≤ sSup ((fun s : ℝ≥0 => X s pair.1) ''
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2})
    have h0 : X 0 pair.1 = 0 := congrFun hstart pair.1
    have hmem : (0 : ℝ≥0) ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2} := by
      show (0 : WithTop ℝ≥0) ≤ e pair.2
      by_cases h : e pair.2 = ⊤
      · rw [h]; exact le_top
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← ht]; exact WithTop.coe_le_coe.mpr bot_le
    by_cases hb : BddAbove
        ((fun s : ℝ≥0 => X s pair.1) '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2})
    · have hle := le_csSup hb (⟨0, hmem, rfl⟩ :
        X 0 pair.1 ∈ (fun s : ℝ≥0 => X s pair.1) ''
          {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2})
      rw [h0] at hle
      exact hle
    · have hunf : sSup ((fun s : ℝ≥0 => X s pair.1) ''
          {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e pair.2}) = 0 :=
        Real.sSup_of_not_bddAbove hb
      exact hunf.ge
  -- Measurability from the Appell clause at k = 1: Q 1 = X + C (coeff 0).
  obtain ⟨hQ0, hLadder, hCent⟩ := hQ
  have hderiv : (Q 1).derivative = 1 := by
    have h := hLadder 0 hn
    rw [hQ0] at h
    simpa using h
  have hcoeff1 : (Q 1).coeff 1 = 1 := by
    have h : ((Q 1).derivative).coeff 0 = (1 : Polynomial ℝ).coeff 0 :=
      congrArg (fun p : Polynomial ℝ => p.coeff 0) hderiv
    rw [Polynomial.coeff_derivative] at h
    simpa using h
  have hcoeff2 : ∀ k : ℕ, 2 ≤ k → (Q 1).coeff k = 0 := by
    intro k hk
    have h : ((Q 1).derivative).coeff (k - 1) = (1 : Polynomial ℝ).coeff (k - 1) :=
      congrArg (fun p : Polynomial ℝ => p.coeff (k - 1)) hderiv
    rw [Polynomial.coeff_derivative] at h
    have hkc : k - 1 + 1 = k := by omega
    rw [hkc] at h
    have h1 : (1 : Polynomial ℝ).coeff (k - 1) = 0 := by
      rw [Polynomial.coeff_one]
      exact if_neg (by omega)
    rw [h1] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)
  have hQ1 : Q 1 = Polynomial.X + Polynomial.C ((Q 1).coeff 0) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [hcoeff1]
      · have hk2 : 2 ≤ k := by omega
        rw [hcoeff2 k hk2]
        simp [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
          hk0, hk1, Ne.symm hk1]
  have heval : ∀ y : ℝ, (Q 1).eval y = y + (Q 1).coeff 0 := by
    intro y
    rw [hQ1]
    simp
  obtain ⟨hInt1, -⟩ := hCent 1 le_rfl hn
  have hsm : AEStronglyMeasurable
      (fun pair => (Kyprianou.Ch09.B1.expMaximum X e pair) + (Q 1).coeff 0)
      (P.prod ν) := by
    have h := hInt1.aestronglyMeasurable
    rwa [show (fun pair => (Q 1).eval (Kyprianou.Ch09.B1.expMaximum X e pair)) =
        (fun pair => (Kyprianou.Ch09.B1.expMaximum X e pair) + (Q 1).coeff 0)
        from funext fun pair => heval _] at h
  have hMeas : AEMeasurable (Kyprianou.Ch09.B1.expMaximum X e) (P.prod ν) := by
    have hc : AEStronglyMeasurable (fun _ : Ω × E => (Q 1).coeff 0) (P.prod ν) :=
      aestronglyMeasurable_const
    have h := (hsm.sub hc).aemeasurable
    have hfun : (fun pair => (Kyprianou.Ch09.B1.expMaximum X e pair) + (Q 1).coeff 0) -
        (fun _ : Ω × E => (Q 1).coeff 0) = Kyprianou.Ch09.B1.expMaximum X e := by
      funext pair
      simp [Pi.sub_apply]
    rwa [hfun] at h
  refine ⟨hMeas, Filter.Eventually.of_forall hnn,
    Measure.isProbabilityMeasure_map hMeas, ?_⟩
  obtain ⟨g, hgmeas, hgg⟩ := hMeas
  have hnull : (P.prod ν)
      {pair : Ω × E | g pair ≠ Kyprianou.Ch09.B1.expMaximum X e pair} = 0 :=
    MeasureTheory.ae_iff.1 hgg.symm
  rw [Measure.map_congr hgg, Measure.map_apply hgmeas measurableSet_Iio]
  apply measure_mono_null _ hnull
  intro pair hp hEq
  simp only [Set.mem_preimage, Set.mem_Iio] at hp
  rw [hEq] at hp
  exact absurd hp (not_lt_of_ge (hnn pair))
