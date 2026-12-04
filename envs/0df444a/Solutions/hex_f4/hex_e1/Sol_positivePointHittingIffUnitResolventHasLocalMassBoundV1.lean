-- Prove2me | solution 1 for positivePointHittingIffUnitResolventHasLocalMassBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:23:56.35488+00:00
-- url     : https://prove2.me/submissions/bbab1469-fc27-4977-89d0-48a06c3d4331

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_61.hex_a4.Thm_nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1
import Theorems.hex_da.hex_06.Thm_unitResolventDiscountedPointAndIntervalEntranceBoundsV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1) :
    {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty ↔
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
        ENNReal.ofReal ((2:ℝ)^n) * M {x | |x| ≤ (((2:ℝ)^n)⁻¹)} ≤ C := by
  have scaledIntervalOccupationLowerBoundsForcePositiveHitLimitV1
      (M : Measure ℝ) [IsFiniteMeasure M]
      (a b : ℝ) (hmass : 0 < M (Icc a b))
      (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1)
      (B : ℝ≥0∞) (hB : B ≠ ⊤)
      (H : ℕ → ℝ → ℝ≥0∞) (hHm : ∀ n, Measurable (H n))
      (hH1 : ∀ n x, H n x ≤ 1) (L : ℝ → ℝ≥0∞)
      (hLim : ∀ x, Tendsto (fun n => H n x) atTop (𝓝 (L x)))
      (hbound : ∀ n, ∀ᵐ x ∂volume, ENNReal.ofReal ((r n)⁻¹) *
        M (Icc (x-r n) (x+r n)) ≤ B * H n x) :
      ∃ x ∈ Icc (a-1) (b+1), 0 < L x := by
    classical
    let I := Icc (a-1) (b+1)
    let V := volume.restrict I
    have hI : MeasurableSet I := measurableSet_Icc
    letI : IsFiniteMeasure V := ⟨by simp [V,I,Measure.restrict_apply_univ,Real.volume_Icc]⟩
    have hAvg (n : ℕ) : (2:ℝ≥0∞) * M (Icc a b) ≤ B * ∫⁻ x, H n x ∂V := by
      let c := ENNReal.ofReal ((r n)⁻¹)
      let g (x y : ℝ) : ℝ≥0∞ := if y ∈ Icc (x-r n) (x+r n) then c else 0
      have hg : Measurable (Function.uncurry g) := by
        apply Measurable.ite
        · exact (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
        · exact measurable_const
        · exact measurable_const
      have hleft (x : ℝ) : (∫⁻ y, g x y ∂M) = c * M (Icc (x-r n) (x+r n)) := by
        have h : (fun y => g x y) = (Icc (x-r n) (x+r n)).indicator (fun _ => c) := by
          funext y; by_cases hy : y ∈ Icc (x-r n) (x+r n)
          · rw [indicator_of_mem hy]; exact if_pos hy
          · rw [indicator_of_notMem hy]; exact if_neg hy
        rw [h]; rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
      have hswap (x y : ℝ) : y ∈ Icc (x-r n) (x+r n) ↔ x ∈ Icc (y-r n) (y+r n) := by
        constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
      have hright (y : ℝ) (hy : y ∈ Icc a b) : (∫⁻ x, g x y ∂V) = 2 := by
        have hS : Icc (y-r n) (y+r n) ⊆ I := by
          rintro x ⟨hx₁,hx₂⟩
          exact ⟨by linarith [hy.1,hr1 n],by linarith [hy.2,hr1 n]⟩
        have h : (fun x => g x y) = (Icc (y-r n) (y+r n)).indicator (fun _ => c) := by
          funext x; by_cases hx : x ∈ Icc (y-r n) (y+r n)
          · rw [indicator_of_mem hx]; exact if_pos ((hswap x y).mpr hx)
          · rw [indicator_of_notMem hx]; exact if_neg (fun hp => hx ((hswap x y).mp hp))
        rw [h]; rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
        rw [show V = volume.restrict I from rfl,Measure.restrict_apply measurableSet_Icc,
          inter_eq_left.mpr hS,Real.volume_Icc]
        have he : y+r n-(y-r n)=2*r n := by ring
        rw [he,show c = ENNReal.ofReal ((r n)⁻¹) from rfl,← ENNReal.ofReal_mul (inv_nonneg.mpr (hr n).le)]
        rw [show (r n)⁻¹*(2*r n) = 2 from by field_simp [(hr n).ne'] <;> ring]; norm_num
      calc
        _ = ∫⁻ y, (Icc a b).indicator (fun _ => (2:ℝ≥0∞)) y ∂M := by
          rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
        _ ≤ ∫⁻ y, ∫⁻ x, g x y ∂V ∂M := by
          apply lintegral_mono
          intro y; change (Icc a b).indicator (fun _ => (2:ℝ≥0∞)) y ≤ ∫⁻ x, g x y ∂V
          by_cases hy : y ∈ Icc a b
          · rw [indicator_of_mem hy,hright y hy]
          · rw [indicator_of_notMem hy]
            exact bot_le
        _ = ∫⁻ x, ∫⁻ y, g x y ∂M ∂V := (lintegral_lintegral_swap hg.aemeasurable).symm
        _ ≤ ∫⁻ x, B * H n x ∂V := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (hbound n)] with x hx
          change (∫⁻ y, g x y ∂M) ≤ B * H n x
          rw [hleft x]
          exact hx
        _ = _ := lintegral_const_mul' B (H n) hB
    by_contra! hh
    have hl : Tendsto (fun n => ∫⁻ x, H n x ∂V) atTop (𝓝 (0:ℝ≥0∞)) := by
      rw [← lintegral_zero]; apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1)
      · exact Eventually.of_forall hHm
      · exact Eventually.of_forall (fun n => Eventually.of_forall (hH1 n))
      · rw [lintegral_one]
        exact measure_ne_top _ _
      · filter_upwards [ae_restrict_mem hI] with x hx
        have h := hh x hx; have he : L x = 0 := le_antisymm h bot_le
        simpa only [he] using hLim x
    have ht : Tendsto (fun n => B * (∫⁻ x, H n x ∂V)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl (Or.inr hB)
    have he : (2:ℝ≥0∞) * M (Icc a b) ≤ 0 :=
      ge_of_tendsto ht (Eventually.of_forall hAvg)
    exact not_lt_of_ge he (ENNReal.mul_pos (by norm_num) hmass.ne')
  have scaledIntervalOccupationUpperBoundsOfPositiveDiscountedHitV1
      (M : Measure ℝ) [IsProbabilityMeasure M]
      (h : ℝ → ℝ≥0∞) (hh : Measurable h)
      (hPos : 0 < ∫⁻ x, h x ∂volume)
      (hbound : ∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
        h x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r))) :
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ r : ℝ, 0 < r →
        ENNReal.ofReal r⁻¹ * M (Icc (-r) r) ≤ B := by
    classical
    let H := ∫⁻ x, h x ∂volume
    refine ⟨2 / H, ENNReal.div_ne_top (by norm_num) hPos.ne', ?_⟩
    intro r hr
    let g (x y : ℝ) : ℝ≥0∞ := if y ∈ Icc (x-r) (x+r) then 1 else 0
    have hg : Measurable (Function.uncurry g) := by
      apply Measurable.ite
      · exact (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
      · exact measurable_const
      · exact measurable_const
    have hs (x y : ℝ) : y ∈ Icc (x-r) (x+r) ↔ x ∈ Icc (y-r) (y+r) := by
      constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
    have hl (x : ℝ) : (∫⁻ y, g x y ∂M) = M (Icc (x-r) (x+r)) := by
      have he : (fun y => g x y) = (Icc (x-r) (x+r)).indicator (fun _ => 1) := by
        funext y; by_cases hy : y ∈ Icc (x-r) (x+r)
        · rw [indicator_of_mem hy]; exact if_pos hy
        · rw [indicator_of_notMem hy]; exact if_neg hy
      rw [he,lintegral_indicator measurableSet_Icc,lintegral_one,Measure.restrict_apply_univ]
    have hb : (∫⁻ x, ∫⁻ y, g x y ∂M) = ENNReal.ofReal (2*r) := by
      rw [lintegral_lintegral_swap hg.aemeasurable]
      have hr' (y : ℝ) : (∫⁻ x, g x y) = ENNReal.ofReal (2*r) := by
        have he : (fun x => g x y) = (Icc (y-r) (y+r)).indicator (fun _ => 1) := by
          funext x; by_cases hx : x ∈ Icc (y-r) (y+r)
          · rw [indicator_of_mem hx]; exact if_pos ((hs x y).mpr hx)
          · rw [indicator_of_notMem hx]; exact if_neg (fun hp => hx ((hs x y).mp hp))
        rw [he,lintegral_indicator measurableSet_Icc,lintegral_one,Measure.restrict_apply_univ,
          Real.volume_Icc,show y+r-(y-r)=2*r by ring]
      simp_rw [hr',lintegral_const,measure_univ,mul_one]
    let m := M (Icc (-r) r)
    have hm : m ≠ ⊤ := measure_ne_top _ _
    have hb' : m * H ≤ ENNReal.ofReal (2*r) := by
      rw [← lintegral_const_mul' m h hm, ← hb]
      apply lintegral_mono_ae
      filter_upwards [hbound r hr] with x hx
      change m*h x ≤ ∫⁻ y, g x y ∂M; rw [hl,mul_comm]; exact hx
    have hpos : ENNReal.ofReal r⁻¹ ≠ 0 := by
      simpa only [ne_eq, ENNReal.ofReal_eq_zero] using (not_le.mpr (inv_pos.mpr hr))
    have hfin : ENNReal.ofReal r⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hb'' : ENNReal.ofReal r⁻¹ * (m * H) ≤ 2 := by
      calc
        _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (2*r) := by gcongr
        _ = 2 := ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
      rw [show r⁻¹ * (2*r) = 2 by field_simp [hr.ne'] <;> ring]
      norm_num
    apply (ENNReal.le_div_iff_mul_le (Or.inl hPos.ne') (Or.inr (by norm_num))).mpr
    rw [mul_assoc]; exact hb''
  have dyadicLocalMassBoundIffSomePositiveDiscountOfEntranceComparisonV1
      (M : Measure ℝ) [IsProbabilityMeasure M]
      (h : ℝ → ℝ≥0∞) (hh : Measurable h)
      (hpos : (∃ x, 0 < h x) → 0 < ∫⁻ x, h x ∂volume)
      (G : ℕ → ℝ → ℝ≥0∞) (hGm : ∀ n, Measurable (G n)) (hG1 : ∀ n x, G n x ≤ 1)
      (hGl : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (h x)))
      (hLower : ∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
        h x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r)))
      (hUpper : ∀ n, ∀ᵐ x ∂volume, let r := ((2:ℝ)^(n+1))⁻¹
        M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r))) :
      (∃ x, 0 < h x) ↔ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
        ENNReal.ofReal ((2:ℝ)^n) * M {x | |x| ≤ (((2:ℝ)^n)⁻¹)} ≤ C := by
    classical
    have hset (r : ℝ) : {x : ℝ | |x| ≤ r} = Icc (-r) r := by
      apply Set.ext; intro x; change |x| ≤ r ↔ -r ≤ x ∧ x ≤ r
      exact abs_le
    constructor
    · intro he
      obtain ⟨C,hC,hMass⟩ := scaledIntervalOccupationUpperBoundsOfPositiveDiscountedHitV1
        M h hh (hpos he) hLower
      refine ⟨C,hC,?_⟩
      intro n; simpa only [hset, inv_inv] using hMass (((2:ℝ)^n)⁻¹) (by positivity)
    · rintro ⟨C,hC,hMass⟩
      have hM : M ≠ 0 := by
        intro h0
        have h1 : M univ = 1 := measure_univ
        simpa [h0] using h1
      obtain ⟨N,hN⟩ := exists_pos_ball (μ := M) (0:ℝ) hM
      have hmass : 0 < M (Icc (-(N:ℝ)) N) :=
        hN.trans_le (measure_mono (fun x hx => by
          change dist x 0 < (N:ℝ) at hx
          rw [Real.dist_eq,sub_zero] at hx
          exact abs_le.mp hx.le))
      let r (n : ℕ) : ℝ := ((2:ℝ)^(n+1))⁻¹
      have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
      have hr1 (n : ℕ) : r n ≤ 1 := by
        dsimp [r]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num) : 1 ≤ (2:ℝ)^(n+1))
      have he (n : ℕ) : 2 * r n = ((2:ℝ)^n)⁻¹ := by
        dsimp [r]; rw [pow_succ]
        have hp : (2:ℝ)^n ≠ 0 := by positivity
        field_simp [hp] <;> ring
      have hd (n : ℕ) : ENNReal.ofReal ((r n)⁻¹) = 2 * ENNReal.ofReal ((2:ℝ)^n) := by
        dsimp [r]; rw [inv_inv,pow_succ,mul_comm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      have hbound (n : ℕ) : ∀ᵐ x ∂volume,
          ENNReal.ofReal ((r n)⁻¹) * M (Icc (x-r n) (x+r n)) ≤ (2*C) * G n x := by
        filter_upwards [hUpper n] with x hx
        change M (Icc (x-r n) (x+r n)) ≤ G n x * M (Icc (-(2*r n)) (2*r n)) at hx
        calc
          _ ≤ ENNReal.ofReal ((r n)⁻¹) * (G n x * M (Icc (-(2*r n)) (2*r n))) := by gcongr
          _ = (2 * (ENNReal.ofReal ((2:ℝ)^n) *
              M {x | |x| ≤ (((2:ℝ)^n)⁻¹)})) * G n x := by rw [hd, he, hset]; ac_rfl
          _ ≤ (2*C) * G n x := by gcongr <;> exact hMass n
      obtain ⟨x,_,hx⟩ := scaledIntervalOccupationLowerBoundsForcePositiveHitLimitV1
        M (-(N:ℝ)) N hmass r hr hr1 (2*C) (ENNReal.mul_ne_top (by norm_num) hC)
        G hGm hG1 h hGl hbound
      exact ⟨x,hx⟩
  obtain ⟨h,G,hh,hE,hGm,hG1,hGl,hLower,hUpper⟩ :=
    unitResolventDiscountedPointAndIntervalEntranceBoundsV1 P X hX M hM
  have hsome : (∃ x, 0 < h x) ↔
      {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,(hE x).mp hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,(hE x).mpr hx⟩
  have hpos : (∃ x, 0 < h x) → 0 < ∫⁻ x, h x := by
    intro hn
    have hvol := nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1
      P X hX hNonCompound (hsome.mp hn)
    by_contra! H
    have hzero : (∫⁻ x, h x) = 0 := nonpos_iff_eq_zero.mp H
    have ha := (lintegral_eq_zero_iff hh).mp hzero
    change ∀ᵐ x ∂volume, h x = 0 at ha; rw [ae_iff] at ha
    have he : {x | ¬ h x = 0} = {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} :=
      Set.ext (fun x => (pos_iff_ne_zero).symm.trans (hE x))
    rw [he] at ha; exact hvol.ne' ha
  exact hsome.symm.trans (dyadicLocalMassBoundIffSomePositiveDiscountOfEntranceComparisonV1
    M h hh hpos G hGm hG1 hGl hLower hUpper)
