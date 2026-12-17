-- Prove2me | solution 1 for MindUploadingTheory.anytime_betting_certificate
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T06:22:59.721167+00:00
-- url     : https://prove2.me/submissions/f88b497e-9bf5-4069-bcf3-3b121c6f759b

import Definitions.hex_66.hex_b0.Def_MUT_SequentialCertificates
import Mathlib.Probability.Martingale.Basic
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open MindUploadingTheory

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (X bet : ℕ → Omega → ℝ) (center alpha : ℝ)
    (hc : 0 < center ∧ center < 1) (ha : 0 < alpha ∧ alpha < 1)
    (hXmeas : ∀ n, StronglyMeasurable[F (n+1)] (X n))
    (hbmeas : ∀ n, StronglyMeasurable[F n] (bet n))
    (hXbound : ∀ n, ∀ᵐ w ∂P, 0 ≤ X n w ∧ X n w ≤ 1)
    (hbbound : ∀ n, ∀ᵐ w ∂P, 0 ≤ bet n w ∧ bet n w ≤ 1/center)
    (hmean : ∀ n, ∀ᵐ w ∂P, P[X n | F n] w ≤ center) :
    P.real {w | ∃ n : ℕ, 1/alpha ≤ certificationWealth X bet center n w} ≤ alpha := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨ha0, ha1⟩ := ha
  set W := certificationWealth X bet center with hW
  have hWsucc : ∀ n w, W (n+1) w = W n w * (1 + bet n w * (X n w - center)) := fun n w => rfl
  have hW0 : ∀ w, W 0 w = 1 := fun w => rfl
  have hae : ∀ᵐ w ∂P, ∀ n, 0 ≤ X n w ∧ X n w ≤ 1 ∧ 0 ≤ bet n w ∧ bet n w ≤ 1/center := by
    have h1 := ae_all_iff.mpr hXbound
    have h2 := ae_all_iff.mpr hbbound
    filter_upwards [h1, h2] with w a b n
    exact ⟨(a n).1, (a n).2, (b n).1, (b n).2⟩
  have hWb : ∀ᵐ w ∂P, ∀ n, 0 ≤ W n w ∧ W n w ≤ (1 + 1/center)^n := by
    filter_upwards [hae] with w hw n
    induction n with
    | zero => simp [hW0]
    | succ n ih =>
      obtain ⟨hx0, hx1, hb0, hb1⟩ := hw n
      have hbc : bet n w * center ≤ 1 := by
        have := (le_div_iff₀ hc0).mp hb1
        linarith
      have hf0 : 0 ≤ 1 + bet n w * (X n w - center) := by
        nlinarith [mul_nonneg hb0 hx0]
      have hf1 : 1 + bet n w * (X n w - center) ≤ 1 + 1/center := by
        nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hx1)]
      rw [hWsucc, pow_succ]
      exact ⟨mul_nonneg ih.1 hf0, mul_le_mul ih.2 hf1 hf0 (by positivity)⟩
  have hWm : ∀ n, StronglyMeasurable[F n] (W n) := by
    intro n
    induction n with
    | zero =>
      have : W 0 = fun _ => (1:ℝ) := funext hW0
      rw [this]; exact stronglyMeasurable_const
    | succ n ih =>
      have hX : StronglyMeasurable[F (n+1)] (X n) := hXmeas n
      have hb : StronglyMeasurable[F (n+1)] (bet n) := (hbmeas n).mono (F.mono (Nat.le_succ n))
      have hw : StronglyMeasurable[F (n+1)] (W n) := ih.mono (F.mono (Nat.le_succ n))
      have : W (n+1) = fun w => W n w * (1 + bet n w * (X n w - center)) := funext (hWsucc n)
      rw [this]
      exact hw.mul (stronglyMeasurable_const.add (hb.mul (hX.sub stronglyMeasurable_const)))
  have hint : ∀ n, Integrable (W n) P := fun n =>
    Integrable.of_bound ((hWm n).mono (F.le n)).aestronglyMeasurable ((1 + 1/center)^n)
      (by filter_upwards [hWb] with w hw
          rw [Real.norm_eq_abs, abs_of_nonneg (hw n).1]; exact (hw n).2)
  -- one step: sets measurable w.r.t. F n
  have hstep : ∀ n, ∀ B : Set Omega, MeasurableSet[F n] B →
      ∫ w in B, W (n+1) w ∂P ≤ ∫ w in B, W n w ∂P := by
    intro n B hB
    have hBm : MeasurableSet B := F.le n B hB
    set Y : Omega → ℝ := fun w => W n w * bet n w with hY
    have hYm : StronglyMeasurable[F n] Y := (hWm n).mul (hbmeas n)
    have hYb : ∀ᵐ w ∂P, 0 ≤ Y w ∧ Y w ≤ (1 + 1/center)^n * (1/center) := by
      filter_upwards [hWb, hae] with w hw hw2
      obtain ⟨hx0, hx1, hb0, hb1⟩ := hw2 n
      exact ⟨mul_nonneg (hw n).1 hb0, mul_le_mul (hw n).2 hb1 hb0 (by positivity)⟩
    have hXi : Integrable (X n) P :=
      Integrable.of_bound ((hXmeas n).mono (F.le (n+1))).aestronglyMeasurable 1
        (by filter_upwards [hXbound n] with w hw
            rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2)
    have hYi : Integrable Y P :=
      Integrable.of_bound (hYm.mono (F.le n)).aestronglyMeasurable ((1 + 1/center)^n * (1/center))
        (by filter_upwards [hYb] with w hw
            rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2)
    have hYXi : Integrable (Y * X n) P :=
      Integrable.of_bound ((hYm.mono (F.le n)).mul ((hXmeas n).mono (F.le (n+1)))).aestronglyMeasurable
        ((1 + 1/center)^n * (1/center) * 1)
        (by filter_upwards [hYb, hXbound n] with w hw hx
            rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg hw.1 hx.1)]
            exact mul_le_mul hw.2 hx.2 hx.1 (by positivity))
    have hce : P[Y * X n | F n] =ᵐ[P] Y * P[X n | F n] :=
      condExp_mul_of_stronglyMeasurable_left hYm hYXi hXi
    have key : ∫ w in B, (Y * X n) w ∂P ≤ ∫ w in B, Y w * center ∂P := by
      rw [← setIntegral_condExp (F.le n) hYXi hB]
      calc ∫ w in B, P[Y * X n | F n] w ∂P = ∫ w in B, (Y * P[X n | F n]) w ∂P :=
            setIntegral_congr_ae hBm (by filter_upwards [hce] with w hw _; exact hw)
        _ ≤ ∫ w in B, Y w * center ∂P := by
            refine setIntegral_mono_ae ?_ (hYi.mul_const center).integrableOn ?_
            · exact (integrable_condExp.congr hce).integrableOn
            · filter_upwards [hmean n, hYb] with w hw hy
              exact mul_le_mul_of_nonneg_left hw hy.1
    have hdiff : ∀ w, W (n+1) w = W n w + (Y w * X n w - Y w * center) := by
      intro w; rw [hWsucc]; simp only [hY]; ring
    have hi1 : IntegrableOn (fun w => Y w * X n w) B P := hYXi.integrableOn
    have hi2 : IntegrableOn (fun w => Y w * center) B P := (hYi.mul_const center).integrableOn
    calc ∫ w in B, W (n+1) w ∂P = ∫ w in B, (W n w + (Y w * X n w - Y w * center)) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hdiff)
      _ = ∫ w in B, W n w ∂P + (∫ w in B, Y w * X n w ∂P - ∫ w in B, Y w * center ∂P) := by
          have e1 : ∫ w in B, (Y w * X n w - Y w * center) ∂P
              = ∫ w in B, Y w * X n w ∂P - ∫ w in B, Y w * center ∂P := integral_sub hi1 hi2
          have e2 : ∫ w in B, (W n w + (Y w * X n w - Y w * center)) ∂P
              = ∫ w in B, W n w ∂P + ∫ w in B, (Y w * X n w - Y w * center) ∂P :=
            integral_add (hint n).integrableOn (hi1.sub hi2)
          rw [e2, e1]
      _ ≤ ∫ w in B, W n w ∂P := by
          have := key; simp only [Pi.mul_apply] at this; linarith
  set L : ℝ := 1 / alpha with hL
  have hL1 : 1 < L := by rw [hL, lt_div_iff₀ ha0]; linarith
  have hL0 : 0 < L := by linarith
  set A : ℕ → Set Omega := fun n => {w | ∃ k ≤ n, L ≤ W k w} with hA
  have hmeask : ∀ k n, k ≤ n → MeasurableSet[F n] {w | L ≤ W k w} := fun k n hk =>
    (((hWm k).mono (F.mono hk)).measurable) (measurableSet_Ici : MeasurableSet (Set.Ici L))
  have hAm : ∀ n, MeasurableSet[F n] (A n) := by
    intro n
    have : A n = ⋃ k ∈ Finset.range (n+1), {w | L ≤ W k w} := by
      ext w; simp [hA, Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k hk =>
      hmeask k n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hAm' : ∀ n, MeasurableSet (A n) := fun n => F.le n _ (hAm n)
  have hH : ∀ n, ∫ w in (A n)ᶜ, W n w ∂P + L * P.real (A n) ≤ 1 := by
    intro n
    induction n with
    | zero =>
      have : A 0 = ∅ := by
        ext w; simp [hA, hW0]; linarith
      rw [this]; simp [hW0]
    | succ n ih =>
      set D : Set Omega := (A n)ᶜ ∩ {w | L ≤ W (n+1) w} with hD
      set Ev : Set Omega := (A n)ᶜ ∩ {w | W (n+1) w < L} with hEv
      have hWm1 : MeasurableSet {w | L ≤ W (n+1) w} :=
        F.le (n+1) _ (hmeask (n+1) (n+1) le_rfl)
      have hDm : MeasurableSet D := (hAm' n).compl.inter hWm1
      have hEm : MeasurableSet Ev := (hAm' n).compl.inter (by
        have : {w | W (n+1) w < L} = {w | L ≤ W (n+1) w}ᶜ := by ext w; simp
        rw [this]; exact hWm1.compl)
      have hAeq : A (n+1) = A n ∪ D := by
        ext w
        simp only [hA, hD, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨k, hk, hLk⟩
          by_cases h : ∃ k ≤ n, L ≤ W k w
          · exact Or.inl h
          · right
            refine ⟨h, ?_⟩
            rcases Nat.lt_or_ge k (n+1) with h1 | h1
            · exact absurd ⟨k, Nat.lt_succ_iff.mp h1, hLk⟩ h
            · have : k = n+1 := le_antisymm hk h1
              rw [← this]; exact hLk
        · rintro (⟨k, hk, hLk⟩ | ⟨_, h⟩)
          · exact ⟨k, by omega, hLk⟩
          · exact ⟨n+1, le_rfl, h⟩
      have hAc : (A (n+1))ᶜ = Ev := by
        ext w
        simp only [hAeq, hD, hEv, Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff,
          Set.mem_setOf_eq, not_or, not_and, not_le]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
      have hdisjAD : Disjoint (A n) D := by
        rw [Set.disjoint_left]; intro w hw hwD; exact hwD.1 hw
      have hdisjED : Disjoint Ev D := by
        rw [Set.disjoint_left]; intro w hw hwD
        have h1 : W (n+1) w < L := hw.2
        have h2 : L ≤ W (n+1) w := hwD.2
        linarith
      have hsplit : (A n)ᶜ = Ev ∪ D := by
        ext w
        simp only [hD, hEv, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · intro h; by_cases hh : L ≤ W (n+1) w
          · exact Or.inr ⟨h, hh⟩
          · exact Or.inl ⟨h, not_le.mp hh⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hint1 : ∀ S : Set Omega, IntegrableOn (W (n+1)) S P := fun S => (hint (n+1)).integrableOn
      have hsplitInt : ∫ w in (A n)ᶜ, W (n+1) w ∂P =
          ∫ w in Ev, W (n+1) w ∂P + ∫ w in D, W (n+1) w ∂P := by
        rw [hsplit]; exact setIntegral_union hdisjED hDm (hint1 _) (hint1 _)
      have hDlow : L * P.real D ≤ ∫ w in D, W (n+1) w ∂P := by
        have h1 : ∫ w in D, L ∂P ≤ ∫ w in D, W (n+1) w ∂P :=
          setIntegral_mono_on (integrableOn_const) (hint1 _) hDm (fun w hw => hw.2)
        rw [setIntegral_const] at h1
        simpa [mul_comm] using h1
      have hAreal : P.real (A (n+1)) = P.real (A n) + P.real D := by
        rw [hAeq]; exact measureReal_union hdisjAD hDm
      have hstepn := hstep n (A n)ᶜ (hAm n).compl
      rw [hAc, hAreal]
      linarith
  -- conclude
  have hunion : {w | ∃ n : ℕ, 1/alpha ≤ W n w} = ⋃ n, A n := by
    ext w; simp only [Set.mem_setOf_eq, Set.mem_iUnion, hA, ← hL]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, n, le_rfl, hn⟩
    · rintro ⟨n, k, _, hk⟩; exact ⟨k, hk⟩
  have hAmono : Monotone A := by
    intro a b hab w ⟨k, hk, hLk⟩; exact ⟨k, hk.trans hab, hLk⟩
  have hAbound : ∀ n, P.real (A n) ≤ alpha := by
    intro n
    have h0 : 0 ≤ ∫ w in (A n)ᶜ, W n w ∂P :=
      integral_nonneg_of_ae (ae_restrict_of_ae (by filter_upwards [hWb] with w hw; exact (hw n).1))
    have h1 := hH n
    have h2 : L * P.real (A n) ≤ 1 := by linarith
    calc P.real (A n) = alpha * (L * P.real (A n)) := by rw [hL]; field_simp
      _ ≤ alpha * 1 := by gcongr
      _ = alpha := mul_one _
  rw [hunion]
  have hle : P (⋃ n, A n) ≤ ENNReal.ofReal alpha := by
    rw [hAmono.measure_iUnion]
    refine iSup_le fun n => ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha0.le).mpr (hAbound n)
  exact ENNReal.toReal_le_of_le_ofReal ha0.le hle
