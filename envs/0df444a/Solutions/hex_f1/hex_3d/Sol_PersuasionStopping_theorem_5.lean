-- Prove2me | solution 1 for PersuasionStopping.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:01:12.891566+00:00
-- url     : https://prove2.me/submissions/cb283327-bcf3-4657-b472-5925aa88292c

import Mathlib
import Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace T5

open PersuasionStopping

/-- right derivative -/
noncomputable def phi (Γ : ℝ → ℝ) (y : ℝ) : ℝ := derivWithin Γ (Ioi y) y

/-- the kernel of the representation of a convex function around `1/2` -/
noncomputable def kk (m x : ℝ) : ℝ := if x ≤ 1/2 then max (x - m) 0 else max (m - x) 0

/-- clamped version of `Γ` -/
noncomputable def Gc (Γ : ℝ → ℝ) (m : ℝ) : ℝ := Γ (max 0 (min m 1))

/-- tangent line at `1/2` -/
noncomputable def aff (Γ : ℝ → ℝ) (m : ℝ) : ℝ := Γ (1/2) + phi Γ (1/2) * (m - 1/2)

/-- the integrated cdf difference -/
noncomputable def DD (μ0 ρ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x, (μ0.real (Icc 0 y) - ρ.real (Icc 0 y))

lemma ae_of_compl {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} (h : μ sᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ s := ae_iff.2 h

lemma clamp_mem (m : ℝ) : max 0 (min m 1) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp_eq {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) : max 0 (min m 1) = m := by
  rw [min_eq_left hm.2, max_eq_right hm.1]

lemma Gc_eq (Γ : ℝ → ℝ) {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) : Gc Γ m = Γ m := by
  unfold Gc; rw [clamp_eq hm]

lemma Gc_cont {Γ : ℝ → ℝ} (hΓc : ContinuousOn Γ (Icc 0 1)) : Continuous (Gc Γ) :=
  hΓc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) clamp_mem

lemma Gc_int {Γ : ℝ → ℝ} (hΓc : ContinuousOn Γ (Icc 0 1)) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Integrable (Gc Γ) ρ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hΓc
  exact Integrable.of_bound (Gc_cont hΓc).aestronglyMeasurable K
    (ae_of_all _ fun m => hK _ (clamp_mem m))

lemma measurable_kk : Measurable (fun q : ℝ × ℝ => kk q.1 q.2) := by
  unfold kk
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) (by fun_prop)

lemma continuous_kk (x : ℝ) : Continuous (fun m => kk m x) := by
  unfold kk; split_ifs <;> fun_prop

lemma kk_nonneg (m x : ℝ) : 0 ≤ kk m x := by
  unfold kk; split_ifs <;> exact le_max_right _ _

lemma sigmaFinite_nu (Γ : ℝ → ℝ) (ν : Measure ℝ) (hν : ContModel.IsSecondDerivMeasure Γ ν) :
    SigmaFinite ν := by
  refine Measure.sigmaFinite_of_countable (S := insert ((Ioo (0:ℝ) 1)ᶜ)
    (range fun n : ℕ => Ioc (1/((n:ℝ)+3)) (1 - 1/((n:ℝ)+3)))) ((countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩)
    · rw [hν.1]; exact ENNReal.zero_lt_top
    · have h3 : (0:ℝ) < (n:ℝ)+3 := by positivity
      have h1 : 0 < 1/((n:ℝ)+3) := by positivity
      have h13 : 1/((n:ℝ)+3) ≤ 1/3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      rw [hν.2 _ _ h1 (by linarith) (by linarith)]
      exact ENNReal.ofReal_lt_top
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.2 hx.2))
      have h13 : 1/((n:ℝ)+3) ≤ 1/((n:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      refine mem_sUnion.2 ⟨_, mem_insert_of_mem _ ⟨n, rfl⟩, ?_⟩
      have := min_le_left x (1 - x)
      have := min_le_right x (1 - x)
      exact ⟨by linarith, by linarith⟩
    · exact mem_sUnion.2 ⟨_, mem_insert _ _, hx⟩

section Rep

variable {Γ : ℝ → ℝ} {ν : Measure ℝ}

lemma phi_mono (hΓ : ConvexOn ℝ (Icc 0 1) Γ) : MonotoneOn (phi Γ) (Ioo 0 1) := by
  have := hΓ.monotoneOn_rightDeriv
  rwa [interior_Icc] at this

lemma phi_ii (hΓ : ConvexOn ℝ (Icc 0 1) Γ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (phi Γ) volume a b := by
  apply MonotoneOn.intervalIntegrable
  apply (phi_mono hΓ).mono
  rw [uIcc_of_le hab]; exact Icc_subset_Ioo ha hb

lemma ftc (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) : Γ b - Γ a = ∫ y in a..b, phi Γ y := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
  · exact hΓc.mono (Icc_subset_Icc ha.le hb.le)
  · intro y hy
    exact hΓ.hasDerivWithinAt_rightDeriv_of_mem_interior
      (by rw [interior_Icc]; exact ⟨ha.trans hy.1, hy.2.trans hb⟩)
  · exact phi_ii hΓ ha hab hb

lemma tonelli_up (ν : Measure ℝ) [SigmaFinite ν] (a b : ℝ) :
    ∫⁻ y in Ioc a b, ν (Ioc a y) =
      ∫⁻ x, (Ioc a b).indicator (fun x => ENNReal.ofReal (b - x)) x ∂ν := by
  set S : Set (ℝ × ℝ) := {q | a < q.2 ∧ q.2 ≤ q.1} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have h1 : ∀ y, ν (Ioc a y) = ∫⁻ x, S.indicator 1 (y, x) ∂ν := by
    intro y
    rw [← lintegral_indicator_one measurableSet_Ioc]
    congr 1
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun y x => S.indicator 1 (y, x))
    ((measurable_one.indicator hS).aemeasurable)]
  congr 1; ext x
  by_cases hx : a < x
  · have e : (fun y => S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) = (Ici x).indicator 1 := by
      ext y; simp [S, indicator_apply, hx]
    rw [e, lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
    have e2 : Ici x ∩ Ioc a b = Icc x b := by
      ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [e2, Real.volume_Icc]
    by_cases hxb : x ≤ b
    · rw [indicator_of_mem (show x ∈ Ioc a b from ⟨hx, hxb⟩)]
    · rw [indicator_of_notMem (fun h => hxb h.2), ENNReal.ofReal_eq_zero.2 (by linarith)]
  · have e : (fun y => S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) = 0 := by
      ext y; simp [S, indicator_apply, hx]
    rw [e, show (0 : ℝ → ℝ≥0∞) = fun _ => 0 from rfl, lintegral_zero, indicator_of_notMem (fun h => hx h.1)]

lemma tonelli_down (ν : Measure ℝ) [SigmaFinite ν] (a b : ℝ) :
    ∫⁻ y in Ioc a b, ν (Ioc y b) =
      ∫⁻ x, (Ioc a b).indicator (fun x => ENNReal.ofReal (x - a)) x ∂ν := by
  set S : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.2 ≤ b} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h1 : ∀ y, ν (Ioc y b) = ∫⁻ x, S.indicator 1 (y, x) ∂ν := by
    intro y
    rw [← lintegral_indicator_one measurableSet_Ioc]
    congr 1
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun y x => S.indicator 1 (y, x))
    ((measurable_one.indicator hS).aemeasurable)]
  congr 1; ext x
  by_cases hx : x ≤ b
  · have e : (fun y => S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) = (Iio x).indicator 1 := by
      ext y; simp [S, indicator_apply, hx]
    rw [e, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    have e2 : Iio x ∩ Ioc a b = Ioo a x := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [e2, Real.volume_Ioo]
    by_cases hax : a < x
    · rw [indicator_of_mem (show x ∈ Ioc a b from ⟨hax, hx⟩)]
    · rw [indicator_of_notMem (fun h => hax h.1), ENNReal.ofReal_eq_zero.2 (by linarith)]
  · have e : (fun y => S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) = 0 := by
      ext y; simp only [S, indicator_apply, mem_setOf_eq, Pi.zero_apply]
      split_ifs with h
      · exact absurd h.2 hx
      · rfl
    rw [e, show (0 : ℝ → ℝ≥0∞) = fun _ => 0 from rfl, lintegral_zero, indicator_of_notMem (fun h => hx h.2)]

lemma rep_up (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν) [SigmaFinite ν] {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) :
    0 ≤ Γ b - Γ a - phi Γ a * (b - a) ∧
    ∫⁻ x, (Ioc a b).indicator (fun x => ENNReal.ofReal (b - x)) x ∂ν =
      ENNReal.ofReal (Γ b - Γ a - phi Γ a * (b - a)) := by
  have hII := phi_ii hΓ ha hab hb
  have hE : Γ b - Γ a - phi Γ a * (b - a) = ∫ y in a..b, (phi Γ y - phi Γ a) := by
    rw [intervalIntegral.integral_sub hII intervalIntegrable_const, intervalIntegral.integral_const,
      ← ftc hΓ hΓc ha hab hb, smul_eq_mul]; ring
  have hnn : ∀ y ∈ Ioc a b, 0 ≤ phi Γ y - phi Γ a := fun y hy =>
    sub_nonneg.2 (phi_mono hΓ ⟨ha, by linarith⟩ ⟨ha.trans hy.1, by linarith [hy.2]⟩ hy.1.le)
  rw [hE, intervalIntegral.integral_of_le hab]
  refine ⟨setIntegral_nonneg measurableSet_Ioc hnn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (hII.sub intervalIntegrable_const).1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using hnn y hy),
    ← tonelli_up]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  exact (hν.2 a y ha hy.1 (by linarith [hy.2]))

lemma rep_down (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν) [SigmaFinite ν] {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) :
    0 ≤ Γ a - Γ b + phi Γ b * (b - a) ∧
    ∫⁻ x, (Ioc a b).indicator (fun x => ENNReal.ofReal (x - a)) x ∂ν =
      ENNReal.ofReal (Γ a - Γ b + phi Γ b * (b - a)) := by
  have hII := phi_ii hΓ ha hab hb
  have hE : Γ a - Γ b + phi Γ b * (b - a) = ∫ y in a..b, (phi Γ b - phi Γ y) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hII, intervalIntegral.integral_const,
      ← ftc hΓ hΓc ha hab hb, smul_eq_mul]; ring
  have hnn : ∀ y ∈ Ioc a b, 0 ≤ phi Γ b - phi Γ y := fun y hy =>
    sub_nonneg.2 (phi_mono hΓ ⟨ha.trans hy.1, by linarith [hy.2]⟩ ⟨ha.trans_le hab, hb⟩ hy.2)
  rw [hE, intervalIntegral.integral_of_le hab]
  refine ⟨setIntegral_nonneg measurableSet_Ioc hnn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_const.sub hII).1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using hnn y hy),
    ← tonelli_down]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  rcases eq_or_lt_of_le hy.2 with h | h
  · subst h; simp
  · exact (hν.2 y b (ha.trans hy.1) h hb)

lemma rep_int (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν) [SigmaFinite ν] {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    0 ≤ Γ m - aff Γ m ∧ ∫⁻ x, ENNReal.ofReal (kk m x) ∂ν = ENNReal.ofReal (Γ m - aff Γ m) := by
  unfold aff
  rcases le_total (1/2) m with h | h
  · obtain ⟨h1, h2⟩ := rep_up hΓ hΓc hν (a := 1/2) (b := m) (by norm_num) h hm.2
    refine ⟨by linarith, ?_⟩
    rw [show Γ m - (Γ (1/2) + phi Γ (1/2) * (m - 1/2)) = Γ m - Γ (1/2) - phi Γ (1/2) * (m - 1/2)
      by ring, ← h2]
    congr 1; ext x
    unfold kk
    by_cases hx : x ≤ 1/2
    · rw [if_pos hx, indicator_of_notMem (fun h' => by linarith [h'.1]),
        ENNReal.ofReal_eq_zero.2 (max_le (by linarith) le_rfl)]
    · rw [if_neg hx]
      by_cases hxm : x ≤ m
      · rw [indicator_of_mem (show x ∈ Ioc (1/2) m from ⟨by linarith, hxm⟩),
          max_eq_left (by linarith)]
      · rw [indicator_of_notMem (fun h' => hxm h'.2),
          ENNReal.ofReal_eq_zero.2 (max_le (by linarith) le_rfl)]
  · obtain ⟨h1, h2⟩ := rep_down hΓ hΓc hν (a := m) (b := 1/2) hm.1 h (by norm_num)
    refine ⟨by linarith, ?_⟩
    rw [show Γ m - (Γ (1/2) + phi Γ (1/2) * (m - 1/2)) = Γ m - Γ (1/2) + phi Γ (1/2) * (1/2 - m)
      by ring, ← h2]
    congr 1; ext x
    unfold kk
    by_cases hx : x ≤ 1/2
    · rw [if_pos hx]
      by_cases hxm : m < x
      · rw [indicator_of_mem (show x ∈ Ioc m (1/2) from ⟨hxm, hx⟩), max_eq_left (by linarith)]
      · rw [indicator_of_notMem (fun h' => hxm h'.1),
          ENNReal.ofReal_eq_zero.2 (max_le (by linarith) le_rfl)]
    · rw [if_neg hx, indicator_of_notMem (fun h' => hx h'.2),
        ENNReal.ofReal_eq_zero.2 (max_le (by linarith) le_rfl)]

lemma rep_lim (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν) [SigmaFinite ν] {m0 : ℝ}
    (hm0 : m0 ∈ Icc (0:ℝ) 1) (ms : ℕ → ℝ) (hms : ∀ n, ms n ∈ Ioo (0:ℝ) 1)
    (hlim : Tendsto ms atTop (𝓝 m0))
    (hmono : ∀ x, Monotone fun n => ENNReal.ofReal (kk (ms n) x)) :
    0 ≤ Γ m0 - aff Γ m0 ∧ ∫⁻ x, ENNReal.ofReal (kk m0 x) ∂ν = ENNReal.ofReal (Γ m0 - aff Γ m0) := by
  have hT1 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (kk (ms n) x) ∂ν) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (kk m0 x) ∂ν)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (ae_of_all _ hmono)
      (ae_of_all _ fun x => ?_)
    · exact (ENNReal.measurable_ofReal.comp
        (measurable_kk.comp (measurable_const.prodMk measurable_id))).aemeasurable
    · exact ENNReal.tendsto_ofReal (((continuous_kk x).tendsto m0).comp hlim)
  have hlimW : Tendsto ms atTop (𝓝[Icc 0 1] m0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => Ioo_subset_Icc_self (hms n)⟩
  have hR : Tendsto (fun n => Γ (ms n) - aff Γ (ms n)) atTop (𝓝 (Γ m0 - aff Γ m0)) := by
    unfold aff
    exact ((hΓc m0 hm0).tendsto.comp hlimW).sub (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hlim.sub tendsto_const_nhds)))
  have hT2 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (kk (ms n) x) ∂ν) atTop
      (𝓝 (ENNReal.ofReal (Γ m0 - aff Γ m0))) := by
    have := ENNReal.tendsto_ofReal hR
    refine this.congr (fun n => ?_)
    exact ((rep_int hΓ hΓc hν (hms n)).2).symm
  refine ⟨ge_of_tendsto' hR (fun n => (rep_int hΓ hΓc hν (hms n)).1), tendsto_nhds_unique hT1 hT2⟩

lemma rep_all (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν) [SigmaFinite ν] {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) :
    0 ≤ Γ m - aff Γ m ∧ ∫⁻ x, ENNReal.ofReal (kk m x) ∂ν = ENNReal.ofReal (Γ m - aff Γ m) := by
  rcases eq_or_lt_of_le hm.1 with h0 | h0
  · subst h0
    refine rep_lim hΓ hΓc hν hm (fun n => (1/2) / ((n:ℝ) + 2)) (fun n => ?_) ?_ ?_
    · have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one h2]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · intro x i j hij
      have hi : (0:ℝ) < (i:ℝ) + 2 := by positivity
      have hj' : (1/2) / ((j:ℝ) + 2) ≤ (1/2) / ((i:ℝ) + 2) :=
        div_le_div_of_nonneg_left (by norm_num) hi (by
          have : (i:ℝ) ≤ j := Nat.cast_le.2 hij
          linarith)
      have hjc : (1/2) / ((j:ℝ) + 2) ≤ 1/2 :=
        div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      have hic : (1/2) / ((i:ℝ) + 2) ≤ 1/2 :=
        div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
      apply ENNReal.ofReal_le_ofReal
      simp only [kk]
      split_ifs with hx
      · exact max_le_max (by linarith) le_rfl
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · rcases eq_or_lt_of_le hm.2 with h1 | h1
    · subst h1
      refine rep_lim hΓ hΓc hν hm (fun n => 1 - (1/2) / ((n:ℝ) + 2)) (fun n => ?_) ?_ ?_
      · have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
        have : (1/2) / ((n:ℝ) + 2) < 1 := by
          rw [div_lt_one h2]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        have : 0 < (1/2) / ((n:ℝ) + 2) := by positivity
        exact ⟨by linarith, by linarith⟩
      · have h0' : Tendsto (fun n : ℕ => (1/2:ℝ) / ((n:ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h0'
      · intro x i j hij
        have hi : (0:ℝ) < (i:ℝ) + 2 := by positivity
        have hj' : (1/2) / ((j:ℝ) + 2) ≤ (1/2) / ((i:ℝ) + 2) :=
          div_le_div_of_nonneg_left (by norm_num) hi (by
            have : (i:ℝ) ≤ j := Nat.cast_le.2 hij
            linarith)
        have hjc : (1/2) / ((j:ℝ) + 2) ≤ 1/2 :=
          div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
        have hic : (1/2) / ((i:ℝ) + 2) ≤ 1/2 :=
          div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
        apply ENNReal.ofReal_le_ofReal
        simp only [kk]
        split_ifs with hx
        · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        · exact max_le_max (by linarith) le_rfl
    · exact rep_int hΓ hΓc hν ⟨h0, h1⟩

end Rep

section CO

variable {Γ : ℝ → ℝ} {ν : Measure ℝ}

lemma int_id (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0) :
    Integrable (fun m : ℝ => m) ρ := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_of_compl hρ] with m hm
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hm.1], hm.2⟩

lemma int_kk (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0) (x : ℝ) :
    Integrable (fun m => kk m x) ρ := by
  refine Integrable.mono' ((integrable_const |x|).add (int_id ρ hρ).abs)
    (continuous_kk x).aestronglyMeasurable (ae_of_all _ fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kk_nonneg m x)]
  simp only [kk, Pi.add_apply]
  split_ifs
  · exact max_le (by linarith [le_abs_self x, neg_abs_le m]) (by positivity)
  · exact max_le (by linarith [neg_abs_le x, le_abs_self m]) (by positivity)

lemma layer (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0) {x : ℝ} (hx : 0 ≤ x) :
    ∫ m, max (x - m) 0 ∂ρ = ∫ y in (0:ℝ)..x, ρ.real (Icc 0 y) := by
  set S : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ q.2} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have h1 : ∀ᵐ m ∂ρ, max (x - m) 0 = ∫ y in Ioc 0 x, S.indicator (1 : ℝ × ℝ → ℝ) (m, y) := by
    filter_upwards [ae_of_compl hρ] with m hm
    have e : (fun y => S.indicator (1 : ℝ × ℝ → ℝ) (m, y)) = (Ici m).indicator 1 := by
      ext y; simp [S, indicator_apply, hm.1]
    rw [e, integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici]
    have hle : volume (Ici m ∩ Ioc 0 x) = ENNReal.ofReal (x - m) := by
      apply le_antisymm
      · calc volume (Ici m ∩ Ioc 0 x) ≤ volume (Icc m x) :=
              measure_mono (fun y hy => ⟨hy.1, hy.2.2⟩)
          _ = _ := Real.volume_Icc
      · rw [← Real.volume_Ioc]
        exact measure_mono (fun y hy => ⟨le_of_lt hy.1, lt_of_le_of_lt hm.1 hy.1, hy.2⟩)
    rw [measureReal_def, hle, ENNReal.toReal_ofReal']
  rw [integral_congr_ae h1, intervalIntegral.integral_of_le hx]
  have hint : Integrable (Function.uncurry fun m y => S.indicator (1 : ℝ × ℝ → ℝ) (m, y))
      (ρ.prod (volume.restrict (Ioc 0 x))) :=
    (integrable_const (1:ℝ)).indicator hS
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : (fun m => S.indicator (1 : ℝ × ℝ → ℝ) (m, y)) = (Icc 0 y).indicator 1 := by
    ext m; simp [S, indicator_apply, mem_Icc]
  simp only
  rw [e, integral_indicator_one measurableSet_Icc]

lemma Fmono (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Monotone (fun y => ρ.real (Icc 0 y)) :=
  fun _ _ hab => measureReal_mono (Icc_subset_Icc_right hab)

lemma A_diff (μ0 ρ : Measure ℝ) [IsProbabilityMeasure μ0] [IsProbabilityMeasure ρ]
    (h0 : μ0 (Icc 0 1)ᶜ = 0) (hρ : ρ (Icc 0 1)ᶜ = 0) (hmean : ∫ x, x ∂ρ = ∫ x, x ∂μ0)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ m, kk m x ∂μ0 = ∫ m, kk m x ∂ρ + DD μ0 ρ x := by
  have hD : DD μ0 ρ x = (∫ y in (0:ℝ)..x, μ0.real (Icc 0 y)) - ∫ y in (0:ℝ)..x, ρ.real (Icc 0 y) :=
    intervalIntegral.integral_sub ((Fmono μ0).intervalIntegrable) ((Fmono ρ).intervalIntegrable)
  have hl0 := layer μ0 h0 hx
  have hlρ := layer ρ hρ hx
  by_cases hx2 : x ≤ 1/2
  · have e : ∀ μ : Measure ℝ, ∫ m, kk m x ∂μ = ∫ m, max (x - m) 0 ∂μ := by
      intro μ; simp only [kk, if_pos hx2]
    rw [e, e, hl0, hlρ, hD]; ring
  · have e : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ (Icc 0 1)ᶜ = 0 →
        ∫ m, kk m x ∂μ = ∫ m, max (x - m) 0 ∂μ + ((∫ m, m ∂μ) - x) := by
      intro μ _ hμ
      have hi : Integrable (fun m => max (x - m) 0) μ :=
        ((integrable_const x).sub (int_id μ hμ)).pos_part
      have e1 : (fun m => kk m x) = fun m => max (x - m) 0 + (m - x) := by
        ext m
        simp only [kk, if_neg hx2]
        rcases le_total m x with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      rw [e1, integral_add hi (show Integrable (fun m : ℝ => m - x) μ from
          (int_id μ hμ).sub (integrable_const x)),
        integral_sub (int_id μ hμ) (integrable_const x), integral_const, probReal_univ, one_smul]
    rw [e μ0 inferInstance h0, e ρ inferInstance hρ, hl0, hlρ, hD, hmean]; ring

lemma LA_meas (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Measurable (fun x => ∫⁻ m, ENNReal.ofReal (kk m x) ∂ρ) := by
  have : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (kk q.2 q.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_kk.comp measurable_swap)
  exact this.lintegral_prod_right'

lemma LA_eq (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν) [SigmaFinite ν]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0) :
    0 ≤ ∫ m, (Gc Γ m - aff Γ m) ∂ρ ∧
    ∫⁻ x, ∫⁻ m, ENNReal.ofReal (kk m x) ∂ρ ∂ν = ENNReal.ofReal (∫ m, (Gc Γ m - aff Γ m) ∂ρ) := by
  have hae : ∀ᵐ m ∂ρ, 0 ≤ Gc Γ m - aff Γ m := by
    filter_upwards [ae_of_compl hρ] with m hm
    rw [Gc_eq Γ hm]; exact (rep_all hΓ hΓc hν hm).1
  have hint : Integrable (fun m => Gc Γ m - aff Γ m) ρ := by
    unfold aff
    exact (Gc_int hΓc ρ).sub ((integrable_const _).add
      (((int_id ρ hρ).sub (integrable_const _)).const_mul _))
  refine ⟨integral_nonneg_of_ae hae, ?_⟩
  have hm2 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (kk q.2 q.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_kk.comp measurable_swap)
  rw [lintegral_lintegral_swap (f := fun x m => ENNReal.ofReal (kk m x)) hm2.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal hint hae]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_compl hρ] with m hm
  rw [(rep_all hΓ hΓc hν hm).2, Gc_eq Γ hm]

lemma int_aff (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0)
    (hΓc : ContinuousOn Γ (Icc 0 1)) :
    ∫ m, (Gc Γ m - aff Γ m) ∂ρ = ∫ m, Gc Γ m ∂ρ - aff Γ (∫ m, m ∂ρ) := by
  unfold aff
  have i1 : Integrable (fun m : ℝ => m - 1/2) ρ := (int_id ρ hρ).sub (integrable_const _)
  have i2 : Integrable (fun m : ℝ => phi Γ (1/2) * (m - 1/2)) ρ := i1.const_mul _
  have i3 : Integrable (fun m : ℝ => Γ (1/2) + phi Γ (1/2) * (m - 1/2)) ρ :=
    (integrable_const _).add i2
  rw [integral_sub (Gc_int hΓc ρ) i3, integral_add (integrable_const _) i2,
    integral_const_mul, integral_sub (int_id ρ hρ) (integrable_const _), integral_const,
    integral_const, probReal_univ, one_smul, one_smul]

theorem co (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν)
    (μ0 ρ : Measure ℝ) [IsProbabilityMeasure μ0] [IsProbabilityMeasure ρ]
    (h0 : μ0 (Icc 0 1)ᶜ = 0) (hρ : ρ (Icc 0 1)ᶜ = 0) (hmean : ∫ x, x ∂ρ = ∫ x, x ∂μ0)
    (hD : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ DD μ0 ρ x) :
    ∫ m, Gc Γ m ∂μ0 = ∫ m, Gc Γ m ∂ρ + (∫⁻ x, ENNReal.ofReal (DD μ0 ρ x) ∂ν).toReal := by
  have := sigmaFinite_nu Γ ν hν
  have hνae : ∀ᵐ x ∂ν, x ∈ Ioo (0:ℝ) 1 := ae_of_compl hν.1
  have key : ∀ᵐ x ∂ν, ∫⁻ m, ENNReal.ofReal (kk m x) ∂μ0 =
      ∫⁻ m, ENNReal.ofReal (kk m x) ∂ρ + ENNReal.ofReal (DD μ0 ρ x) := by
    filter_upwards [hνae] with x hx
    rw [← ofReal_integral_eq_lintegral_ofReal (int_kk μ0 h0 x) (ae_of_all _ fun m => kk_nonneg m x),
      ← ofReal_integral_eq_lintegral_ofReal (int_kk ρ hρ x) (ae_of_all _ fun m => kk_nonneg m x),
      A_diff μ0 ρ h0 hρ hmean hx.1.le,
      ENNReal.ofReal_add (integral_nonneg fun m => kk_nonneg m x) (hD x (Ioo_subset_Icc_self hx))]
  have hsum := lintegral_congr_ae key
  rw [lintegral_add_left (LA_meas ρ)] at hsum
  obtain ⟨n0, e0⟩ := LA_eq hΓ hΓc hν μ0 h0
  obtain ⟨nρ, eρ⟩ := LA_eq hΓ hΓc hν ρ hρ
  rw [e0, eρ] at hsum
  have hfin : (∫⁻ x, ENNReal.ofReal (DD μ0 ρ x) ∂ν) ≠ ⊤ := by
    intro h; rw [h, add_top] at hsum; exact ENNReal.ofReal_ne_top hsum
  have := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal n0,
    ENNReal.toReal_ofReal nρ, int_aff μ0 h0 hΓc, int_aff ρ hρ hΓc, hmean] at this
  linarith

end CO

section Model

variable (C : ContModel) (Λ : Measure ℝ) (mhat s : ℝ → ℝ)

/-- the integrand of the obedience term -/
noncomputable def FF (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  C.U p.1 p.2 - C.U (mhat t) t - s t * p.1 + s t * mhat t

lemma intU (hC : C.Standing) (h : Measure (ℝ × ℝ)) [IsFiniteMeasure h] (hDm : h C.Dmᶜ = 0) :
    Integrable (fun p : ℝ × ℝ => C.U p.1 p.2) h := by
  obtain ⟨K, hK⟩ := hC.U_bdd
  refine Integrable.of_bound hC.U_meas.aestronglyMeasurable K ?_
  filter_upwards [ae_of_compl hDm] with p hp
  rw [Real.norm_eq_abs]; exact hK p hp

lemma intV (hC : C.Standing) (h : Measure (ℝ × ℝ)) [IsFiniteMeasure h] (hDm : h C.Dmᶜ = 0) :
    Integrable (fun p : ℝ × ℝ => C.V p.1 p.2) h := by
  obtain ⟨K, hK⟩ := hC.V_bdd
  refine Integrable.of_bound hC.V_meas.aestronglyMeasurable K ?_
  filter_upwards [ae_of_compl hDm] with p hp
  rw [Real.norm_eq_abs]; exact hK p hp

lemma intFst (h : Measure (ℝ × ℝ)) [IsFiniteMeasure h] (hDm : h C.Dmᶜ = 0) :
    Integrable (fun p : ℝ × ℝ => p.1) h := by
  refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
  filter_upwards [ae_of_compl hDm] with p hp
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hp.1.1], hp.1.2⟩

lemma fubini_id (hC : C.Standing) [IsFiniteMeasure Λ]
    (ha : Integrable (fun τ => C.U (mhat τ) τ) Λ) (hs : Integrable s Λ)
    (hsm : Integrable (fun τ => s τ * mhat τ) Λ)
    (h : Measure (ℝ × ℝ)) [IsProbabilityMeasure h] (hDm : h C.Dmᶜ = 0) :
    Integrable (fun p : ℝ × ℝ => ∫ t in Iio p.2, FF C mhat s t p ∂Λ) h ∧
    ∫ p, (∫ t in Iio p.2, FF C mhat s t p ∂Λ) ∂h =
      ∫ t, (∫ p in {p : ℝ × ℝ | t < p.2}, FF C mhat s t p ∂h) ∂Λ := by
  have hU := intU C hC h hDm
  have h1 := intFst C h hDm
  have hF : Integrable (fun q : ℝ × (ℝ × ℝ) => FF C mhat s q.1 q.2) (Λ.prod h) := by
    have e1 := (integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ)) Λ).mul_prod hU
    have e2 := ha.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : ℝ × ℝ => (1:ℝ)) h)
    have e3 := hs.mul_prod h1
    have e4 := hsm.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : ℝ × ℝ => (1:ℝ)) h)
    refine (((e1.sub e2).sub e3).add e4).congr (ae_of_all _ fun q => ?_)
    simp only [FF, Pi.add_apply, Pi.sub_apply]; ring
  set Sl : Set (ℝ × (ℝ × ℝ)) := {q | q.1 < q.2.2} with hSl
  have hSlm : MeasurableSet Sl := measurableSet_lt measurable_fst measurable_snd.snd
  have hG : Integrable (Sl.indicator fun q => FF C mhat s q.1 q.2) (Λ.prod h) := hF.indicator hSlm
  have eJ : ∀ p : ℝ × ℝ, ∫ t, Sl.indicator (fun q => FF C mhat s q.1 q.2) (t, p) ∂Λ =
      ∫ t in Iio p.2, FF C mhat s t p ∂Λ := by
    intro p
    rw [← integral_indicator measurableSet_Iio]
    congr 1
  have eH : ∀ t : ℝ, ∫ p, Sl.indicator (fun q => FF C mhat s q.1 q.2) (t, p) ∂h =
      ∫ p in {p : ℝ × ℝ | t < p.2}, FF C mhat s t p ∂h := by
    intro t
    rw [← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
    congr 1
  refine ⟨hG.integral_prod_right.congr (ae_of_all _ fun p => eJ p), ?_⟩
  have hsw := integral_integral_swap
    (f := fun t p => Sl.indicator (fun q => FF C mhat s q.1 q.2) (t, p)) hG
  calc ∫ p, (∫ t in Iio p.2, FF C mhat s t p ∂Λ) ∂h
      = ∫ p, ∫ t, Sl.indicator (fun q => FF C mhat s q.1 q.2) (t, p) ∂Λ ∂h :=
        integral_congr_ae (ae_of_all _ fun p => (eJ p).symm)
    _ = ∫ t, ∫ p, Sl.indicator (fun q => FF C mhat s q.1 q.2) (t, p) ∂h ∂Λ := hsw.symm
    _ = _ := integral_congr_ae (ae_of_all _ fun t => eH t)

lemma ell_id [IsFiniteMeasure Λ] (Γ : ℝ → ℝ)
    (ha : Integrable (fun τ => C.U (mhat τ) τ) Λ) (hs : Integrable s Λ)
    (hsm : Integrable (fun τ => s τ * mhat τ) Λ) (m τ : ℝ) :
    C.V m τ + ∫ t in Iio τ, FF C mhat s t (m, τ) ∂Λ = C.ellC Λ Γ mhat s m τ + Γ m := by
  have i1 : Integrable (fun t => C.U (mhat t) t + s t * (m - mhat t)) (Λ.restrict (Iio τ)) := by
    have : (fun t => C.U (mhat t) t + s t * (m - mhat t)) =
        fun t => C.U (mhat t) t + (s t * m - s t * mhat t) := by ext t; ring
    rw [this]; exact (ha.add ((hs.mul_const m).sub hsm)).restrict
  have e : (fun t => FF C mhat s t (m, τ)) =
      fun t => C.U m τ - (C.U (mhat t) t + s t * (m - mhat t)) := by
    ext t; simp only [FF]; ring
  rw [e, integral_sub (integrable_const _) i1, setIntegral_const]
  unfold ContModel.ellC cdf
  rw [smul_eq_mul]; ring

lemma H_sub_slack (hC : C.Standing) (h : Measure (ℝ × ℝ)) [IsFiniteMeasure h]
    (hDm : h C.Dmᶜ = 0) (t : ℝ) :
    (∫ p in {p : ℝ × ℝ | t < p.2}, FF C mhat s t p ∂h) - C.slack h t =
      h.real {p : ℝ × ℝ | t < p.2} *
          C.U ((∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h) / h.real {p : ℝ × ℝ | t < p.2}) t
        - h.real {p : ℝ × ℝ | t < p.2} * C.U (mhat t) t
        - s t * (∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h)
        + h.real {p : ℝ × ℝ | t < p.2} * (s t * mhat t) := by
  have hU := (intU C hC h hDm).restrict (s := {p : ℝ × ℝ | t < p.2})
  have h1 := (intFst C h hDm).restrict (s := {p : ℝ × ℝ | t < p.2})
  have i1 : Integrable (fun p : ℝ × ℝ => C.U p.1 p.2 - C.U (mhat t) t)
      (h.restrict {p : ℝ × ℝ | t < p.2}) := hU.sub (integrable_const _)
  have i2 : Integrable (fun p : ℝ × ℝ => s t * p.1) (h.restrict {p : ℝ × ℝ | t < p.2}) :=
    h1.const_mul _
  have i3 : Integrable (fun p : ℝ × ℝ => C.U p.1 p.2 - C.U (mhat t) t - s t * p.1)
      (h.restrict {p : ℝ × ℝ | t < p.2}) := i1.sub i2
  simp only [FF]
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_sub hU (integrable_const _),
    integral_const_mul, setIntegral_const, setIntegral_const]
  unfold ContModel.slack
  simp only [smul_eq_mul]; ring

lemma PM (h : Measure (ℝ × ℝ)) [IsFiniteMeasure h] (hDm : h C.Dmᶜ = 0) (t : ℝ) :
    (h.real {p : ℝ × ℝ | t < p.2} = 0 → (∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h) = 0) ∧
    0 ≤ (∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h) ∧
    (∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h) ≤ h.real {p : ℝ × ℝ | t < p.2} := by
  refine ⟨fun hP => setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 hP), ?_, ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_of_compl hDm)] with p hp using hp.1.1
  · have h1 := (intFst C h hDm).restrict (s := {p : ℝ × ℝ | t < p.2})
    calc (∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h) ≤ ∫ p in {p : ℝ × ℝ | t < p.2}, (1:ℝ) ∂h :=
          integral_mono_ae h1 (integrable_const _)
            (by filter_upwards [ae_restrict_of_ae (ae_of_compl hDm)] with p hp using hp.1.2)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

lemma diff_nonneg (hC : C.Standing) (h : Measure (ℝ × ℝ)) [IsFiniteMeasure h]
    (hDm : h C.Dmᶜ = 0) {t : ℝ}
    (hsub : ∀ m ∈ Icc (0:ℝ) 1, C.U (mhat t) t + s t * (m - mhat t) ≤ C.U m t) :
    0 ≤ (∫ p in {p : ℝ × ℝ | t < p.2}, FF C mhat s t p ∂h) - C.slack h t := by
  rw [H_sub_slack C mhat s hC h hDm t]
  obtain ⟨h0, hM0, hMP⟩ := PM C h hDm t
  set P := h.real {p : ℝ × ℝ | t < p.2}
  set M := ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h
  rcases eq_or_lt_of_le (hM0.trans hMP) with hP | hP
  · rw [h0 hP.symm, ← hP]; simp
  · have hmem : M / P ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hM0 hP.le, (div_le_one hP).2 hMP⟩
    have h2 := mul_le_mul_of_nonneg_left (hsub _ hmem) hP.le
    have e : P * (M / P) = M := mul_div_cancel₀ M hP.ne'
    have e2 : P * (C.U (mhat t) t + s t * (M / P - mhat t)) =
        P * C.U (mhat t) t + s t * M - P * (s t * mhat t) := by linear_combination (s t) * e
    linarith

lemma diff_zero (hC : C.Standing) (h : Measure (ℝ × ℝ)) [IsFiniteMeasure h]
    (hDm : h C.Dmᶜ = 0) {t : ℝ}
    (hmh : 0 < h.real {p : ℝ × ℝ | t < p.2} →
        mhat t = (∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h) / h.real {p : ℝ × ℝ | t < p.2}) :
    (∫ p in {p : ℝ × ℝ | t < p.2}, FF C mhat s t p ∂h) - C.slack h t = 0 := by
  rw [H_sub_slack C mhat s hC h hDm t]
  obtain ⟨h0, hM0, hMP⟩ := PM C h hDm t
  set P := h.real {p : ℝ × ℝ | t < p.2}
  set M := ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂h
  rcases eq_or_lt_of_le (hM0.trans hMP) with hP | hP
  · rw [h0 hP.symm, ← hP]; simp
  · have e : P * (M / P) = M := mul_div_cancel₀ M hP.ne'
    rw [hmh hP]
    linear_combination (s t) * e

end Model

end T5

open PersuasionStopping T5

theorem solution (C : ContModel) (hC : C.Standing) (g : Measure (ℝ × ℝ)) (Λ ν : Measure ℝ)
    (Γ mhat s : ℝ → ℝ) (hg : C.InDeltaMu0 g) (hΛ : C.IsMultiplier Λ)
    (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν)
    (hsel : C.IsSelectionC g Λ mhat s) (hfoc : C.FOCC g Λ Γ mhat s) (hocc : C.OCC g)
    (hmps : C.MPS g) (hcs : C.ComplSlackC g Λ ν) :
    C.SolvesR1 g := by
  obtain ⟨hgP, hgD, hgmean⟩ := hg
  obtain ⟨hΛf, hΛT⟩ := hΛ
  obtain ⟨hsel1, ha, hs, hsm⟩ := hsel
  have hμ0 := hC.prior_prob
  have hTae : ∀ᵐ t ∂Λ, t ∈ C.Tint := ae_of_compl hΛT
  have hνae : ∀ᵐ x ∂ν, x ∈ Ioo (0:ℝ) 1 := ae_of_compl hν.1
  have hsl0 : 0 ≤ ∫ t, C.slack g t ∂Λ :=
    integral_nonneg_of_ae (by filter_upwards [hTae] with t ht using hocc t ht)
  have hmpnn : ∀ᵐ m ∂ν, 0 ≤ C.mpsSlack g m := by
    filter_upwards [hνae] with m hm using hmps m (Ioo_subset_Icc_self hm)
  have hmp0 : 0 ≤ ∫ m, C.mpsSlack g m ∂ν := integral_nonneg_of_ae hmpnn
  have hlag := hcs.2.2
  unfold ContModel.lagrangianC at hlag
  have hsl : ∫ t, C.slack g t ∂Λ = 0 := by linarith
  have hmp : ∫ m, C.mpsSlack g m ∂ν = 0 := by linarith
  have mapfacts : ∀ h : Measure (ℝ × ℝ), IsProbabilityMeasure h → h C.Dmᶜ = 0 →
      ∫ p, p.1 ∂h = ∫ θ, θ ∂C.μ0 →
      IsProbabilityMeasure (h.map Prod.fst) ∧ (h.map Prod.fst) (Icc 0 1)ᶜ = 0 ∧
      ∫ x, x ∂(h.map Prod.fst) = ∫ x, x ∂C.μ0 ∧ DD C.μ0 (h.map Prod.fst) = C.mpsSlack h ∧
      ∫ p, Gc Γ p.1 ∂h = ∫ x, Gc Γ x ∂(h.map Prod.fst) := by
    intro h hP hD hmean
    refine ⟨Measure.isProbabilityMeasure_map measurable_fst.aemeasurable, ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
      exact measure_mono_null (show Prod.fst ⁻¹' (Icc (0:ℝ) 1)ᶜ ⊆ C.Dmᶜ from
        fun p hp hpD => hp hpD.1) hD
    · rw [integral_map measurable_fst.aemeasurable (by fun_prop)]; exact hmean
    · funext m; unfold DD ContModel.mpsSlack
      congr 1; funext y
      simp only [measureReal_def, Measure.map_apply measurable_fst measurableSet_Icc, Set.prod_univ]
    · rw [integral_map measurable_fst.aemeasurable (Gc_cont hΓc).aestronglyMeasurable]
  obtain ⟨iPg, hρg, hmg, hDg, hGg⟩ := mapfacts g hgP hgD hgmean
  have Vg : ∫ p, C.V p.1 p.2 ∂g = ∫ x, Gc Γ x ∂C.μ0 := by
    obtain ⟨hJi, hJe⟩ := fubini_id C Λ mhat s hC ha hs hsm g hgD
    have hVi := intV C hC g hgD
    have hH : ∫ t, (∫ p in {p : ℝ × ℝ | t < p.2}, FF C mhat s t p ∂g) ∂Λ =
        ∫ t, C.slack g t ∂Λ := by
      refine integral_congr_ae ?_
      filter_upwards [hTae] with t ht
      have := diff_zero C mhat s hC g hgD (hsel1 t ht).2.1
      linarith
    have hsupp : ∀ᵐ p ∂g, InSupport g p := by
      rw [ae_iff]
      apply measure_null_of_locally_null
      intro p hp
      simp only [Set.mem_setOf_eq, InSupport, not_forall, not_lt, nonpos_iff_eq_zero,
        exists_prop] at hp
      obtain ⟨u, hu, hu0⟩ := hp
      exact ⟨u, mem_nhdsWithin_of_mem_nhds hu, hu0⟩
    have hEq : ∫ p, (C.V p.1 p.2 + ∫ t in Iio p.2, FF C mhat s t p ∂Λ) ∂g =
        ∫ p, Gc Γ p.1 ∂g := by
      refine integral_congr_ae ?_
      filter_upwards [hsupp, ae_of_compl hgD] with p hp hpD
      rw [ell_id C Λ mhat s Γ ha hs hsm p.1 p.2, hfoc.2 p hp, zero_add, Gc_eq Γ hpD.1]
    rw [integral_add hVi hJi, hJe, hH, hsl, add_zero] at hEq
    rw [hEq, hGg]
    have := co hΓ hΓc hν C.μ0 (g.map Prod.fst) hC.prior_supp hρg hmg (by rw [hDg]; exact hmps)
    rw [this, hDg, ← ofReal_integral_eq_lintegral_ofReal hcs.2.1 hmpnn, hmp, ENNReal.ofReal_zero,
      ENNReal.toReal_zero, add_zero]
  refine ⟨⟨⟨hgP, hgD, hgmean⟩, hocc, hmps⟩, fun g' hg' => ?_⟩
  obtain ⟨⟨hP', hD', hmean'⟩, hocc', hmps'⟩ := hg'
  obtain ⟨iP', hρ', hm', hD'', hG'⟩ := mapfacts g' hP' hD' hmean'
  obtain ⟨hJi, hJe⟩ := fubini_id C Λ mhat s hC ha hs hsm g' hD'
  have hVi := intV C hC g' hD'
  have hHnn : 0 ≤ ∫ t, (∫ p in {p : ℝ × ℝ | t < p.2}, FF C mhat s t p ∂g') ∂Λ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hTae] with t ht
    have := diff_nonneg C mhat s hC g' hD' (hsel1 t ht).2.2
    have := hocc' t ht
    show (0:ℝ) ≤ _
    linarith
  have hle : ∫ p, (C.V p.1 p.2 + ∫ t in Iio p.2, FF C mhat s t p ∂Λ) ∂g' ≤ ∫ p, Gc Γ p.1 ∂g' := by
    refine integral_mono_ae (hVi.add hJi) ((Gc_int hΓc _).comp_measurable measurable_fst) ?_
    filter_upwards [ae_of_compl hD'] with p hpD
    rw [ell_id C Λ mhat s Γ ha hs hsm p.1 p.2, Gc_eq Γ hpD.1]
    linarith [hfoc.1 p hpD]
  rw [integral_add hVi hJi, hJe] at hle
  have hco := co hΓ hΓc hν C.μ0 (g'.map Prod.fst) hC.prior_supp hρ' hm' (by rw [hD'']; exact hmps')
  have : 0 ≤ (∫⁻ x, ENNReal.ofReal (DD C.μ0 (g'.map Prod.fst) x) ∂ν).toReal := ENNReal.toReal_nonneg
  rw [Vg]
  linarith [hG']
