-- Prove2me | solution 1 for MFIrrev.Equilibrium.sigSq_functional
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:36:32.561081+00:00
-- url     : https://prove2.me/submissions/8ae7184c-0a1d-435b-891a-a1f854d044e6

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevSQ
open MFIrrev.Equilibrium

/-- regularity of a two-state path: right-constancy and finitely many left-jumps -/
structure RegPath (e : ℝ≥0 → Fin 2) : Prop where
  rc : ∀ t : ℝ≥0, ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → e s = e t
  fin : ∀ T : ℝ≥0, {t : ℝ≥0 | t ≤ T ∧ ∀ h : ℝ≥0, 0 < h → ∃ s, s < t ∧ t < s + h ∧ e s ≠ e t}.Finite

/-- dyadic Riemann sum of `g ∘ e` on `[0, r]` -/
noncomputable def RS (g : Fin 2 → ℝ) (N : ℕ) (e : ℝ≥0 → Fin 2) (r : ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range ⌊(r : ℝ) * 2 ^ N⌋₊, g (e ((i : ℝ≥0) / 2 ^ N)) / 2 ^ N

lemma RS_meas (g : Fin 2 → ℝ) (N : ℕ) (r : ℝ≥0) : Measurable fun e : ℝ≥0 → Fin 2 => RS g N e r := by
  unfold RS
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable fun e : ℝ≥0 → Fin 2 => e ((i : ℝ≥0) / 2 ^ N) := measurable_pi_apply _
  exact ((measurable_of_countable g).comp h).div_const _

/-- the left-point step function -/
noncomputable def st (g : Fin 2 → ℝ) (N : ℕ) (e : ℝ≥0 → Fin 2) (u : ℝ) : ℝ :=
  g (e ((⌊u * 2 ^ N⌋₊ : ℝ≥0) / 2 ^ N))

lemma st_meas (g : Fin 2 → ℝ) (N : ℕ) (e : ℝ≥0 → Fin 2) : Measurable (st g N e) := by
  unfold st
  have h1 : Measurable fun u : ℝ => ⌊u * 2 ^ N⌋₊ :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  exact (measurable_from_nat (f := fun k : ℕ => g (e ((k : ℝ≥0) / 2 ^ N)))).comp h1

lemma gbd (g : Fin 2 → ℝ) (j : Fin 2) : |g j| ≤ |g 0| + |g 1| := by
  fin_cases j <;> simp [abs_nonneg]

lemma path_meas (g : Fin 2 → ℝ) (e : ℝ≥0 → Fin 2) (he : RegPath e) :
    Measurable fun u : ℝ => g (e u.toNNReal) := by
  -- right-continuous: limit of right-point step functions
  have hmeas : ∀ N : ℕ, Measurable fun u : ℝ => g (e (((⌊u * 2 ^ N⌋₊ : ℕ) + 1 : ℝ≥0) / 2 ^ N)) := by
    intro N
    have h1 : Measurable fun u : ℝ => ⌊u * 2 ^ N⌋₊ :=
      Nat.measurable_floor.comp (measurable_id.mul_const _)
    exact (measurable_from_nat (f := fun k : ℕ => g (e (((k : ℝ≥0) + 1) / 2 ^ N)))).comp h1
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro u
  apply tendsto_const_nhds.congr'
  obtain ⟨h, hh, hc⟩ := he.rc u.toNNReal
  have hT : Tendsto (fun N : ℕ => (1 : ℝ) / 2 ^ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [(tendsto_order.1 hT).2 (h : ℝ) (by exact_mod_cast hh)] with N hN
  symm
  congr 1
  apply hc
  · rw [← NNReal.coe_le_coe]
    push_cast
    rcases le_or_gt u 0 with hu | hu
    · rw [Real.toNNReal_of_nonpos hu]; positivity
    · rw [Real.coe_toNNReal _ hu.le, le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one _).le
  · rw [← NNReal.coe_lt_coe]
    push_cast
    rcases le_or_gt u 0 with hu | hu
    · rw [Real.toNNReal_of_nonpos hu, Nat.floor_of_nonpos (by nlinarith [pow_pos (two_pos : (0:ℝ) < 2) N])]
      simp only [Nat.cast_zero, zero_add, NNReal.coe_zero]
      linarith [show (1 : ℝ) / 2 ^ N = 1 / 2 ^ N from rfl]
    · rw [Real.coe_toNNReal _ hu.le]
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      have hfl := Nat.floor_le (mul_nonneg hu.le h2.le)
      have : ((⌊u * 2 ^ N⌋₊ : ℝ) + 1) / 2 ^ N ≤ u + 1 / 2 ^ N := by
        rw [div_le_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne']
        linarith
      linarith

lemma path_ii (g : Fin 2 → ℝ) (e : ℝ≥0 → Fin 2) (he : RegPath e) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => g (e u.toNNReal)) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := |g 0| + |g 1|) (by simp)
    (path_meas g e he).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using gbd g (e u.toNNReal)

lemma st_ii (g : Fin 2 → ℝ) (N : ℕ) (e : ℝ≥0 → Fin 2) (a b : ℝ) :
    IntervalIntegrable (st g N e) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := |g 0| + |g 1|) (by simp)
    (st_meas g N e).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    simpa [Real.norm_eq_abs, st] using gbd g _

/-- the Riemann sum is the integral of the step function -/
lemma RS_eq (g : Fin 2 → ℝ) (N : ℕ) (e : ℝ≥0 → Fin 2) (r : ℝ≥0) :
    RS g N e r = ∫ u in (0 : ℝ)..((⌊(r : ℝ) * 2 ^ N⌋₊ : ℝ) / 2 ^ N), st g N e u := by
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hcell : ∀ i : ℕ, ∫ u in ((i : ℝ) / 2 ^ N)..(((i : ℝ) + 1) / 2 ^ N), st g N e u =
      g (e ((i : ℝ≥0) / 2 ^ N)) / 2 ^ N := by
    intro i
    have hle : (i : ℝ) / 2 ^ N ≤ ((i : ℝ) + 1) / 2 ^ N := by gcongr; linarith
    rw [intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc ((i : ℝ) / 2 ^ N) (((i : ℝ) + 1) / 2 ^ N))),
        st g N e u = g (e ((i : ℝ≥0) / 2 ^ N)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [Measure.ae_ne volume (((i : ℝ) + 1) / 2 ^ N)] with u hne hu
      unfold st
      congr 3
      have h1 : (i : ℝ) < u * 2 ^ N := by rw [← div_lt_iff₀ h2]; exact hu.1
      have h3 : u * 2 ^ N < (i : ℝ) + 1 := by
        rw [← lt_div_iff₀ h2]; exact lt_of_le_of_ne hu.2 hne
      have : ⌊u * 2 ^ N⌋₊ = i := by
        rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])]
        exact ⟨h1.le, h3⟩
      rw [this]
    rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).1 hae),
      setIntegral_const]
    rw [Real.volume_real_Ioc_of_le hle, smul_eq_mul]
    field_simp
    ring
  unfold RS
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i : ℝ) / 2 ^ N) (n := ⌊(r : ℝ) * 2 ^ N⌋₊)
    (f := st g N e) (fun i _ => st_ii g N e _ _)
  simp only [Nat.cast_zero, zero_div] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hcell i]
  push_cast
  rfl

lemma RS_tendsto (g : Fin 2 → ℝ) (e : ℝ≥0 → Fin 2) (he : RegPath e) (r : ℝ≥0) :
    Tendsto (fun N => RS g N e r) atTop (𝓝 (∫ u in (0 : ℝ)..(r : ℝ), g (e u.toNNReal))) := by
  set C : ℝ := |g 0| + |g 1| with hC
  set f : ℝ → ℝ := fun u => g (e u.toNNReal) with hf
  have hT : Tendsto (fun N : ℕ => (1 : ℝ) / 2 ^ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  -- (1) L¹ convergence of the step functions on [0, r]
  have hL1 : Tendsto (fun N => ∫ u in Ioc (0 : ℝ) r, |st g N e u - f u|) atTop (𝓝 0) := by
    have h0 : ∫ u in Ioc (0 : ℝ) r, (0 : ℝ) = 0 := by simp
    have key : Tendsto (fun N => ∫ u in Ioc (0 : ℝ) r, |st g N e u - f u|) atTop
        (𝓝 (∫ u in Ioc (0 : ℝ) r, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C) (fun N => ?_) ?_
        (fun N => ?_) ?_
      · exact ((st_meas g N e).sub (path_meas g e he)).abs.aestronglyMeasurable
      · exact (integrableOn_const (by simp)).integrable
      · refine Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs, abs_abs]
        refine (abs_sub _ _).trans ?_
        have := gbd g (e ((⌊u * 2 ^ N⌋₊ : ℝ≥0) / 2 ^ N))
        have := gbd g (e u.toNNReal)
        simp only [st, hf]; linarith
      · have hfin := he.fin r
        set J := {t : ℝ≥0 | t ≤ r ∧ ∀ h : ℝ≥0, 0 < h → ∃ s, s < t ∧ t < s + h ∧ e s ≠ e t} with hJ
        have hnull : volume (((↑) : ℝ≥0 → ℝ) '' J) = 0 := (hfin.image _).measure_zero _
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu huI
        have hu0 : 0 < u := huI.1
        have hu' : u.toNNReal ∉ J := fun h => hu ⟨_, h, Real.coe_toNNReal _ hu0.le⟩
        have hle : u.toNNReal ≤ r := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0.le]; exact huI.2
        simp only [hJ, Set.mem_setOf_eq, not_and] at hu'
        have hu'' := hu' hle
        push_neg at hu''
        obtain ⟨h, hh, hcon⟩ := hu''
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_order.1 hT).2 (h : ℝ) (by exact_mod_cast hh)] with N hN
        have h2 : (0 : ℝ) < 2 ^ N := by positivity
        have hfl := Nat.floor_le (mul_nonneg hu0.le h2.le)
        have hfl2 := Nat.lt_floor_add_one (u * 2 ^ N)
        set q : ℝ≥0 := (⌊u * 2 ^ N⌋₊ : ℝ≥0) / 2 ^ N with hq
        have hqr : (q : ℝ) = (⌊u * 2 ^ N⌋₊ : ℝ) / 2 ^ N := by rw [hq]; push_cast; rfl
        have hq_le : (q : ℝ) ≤ u := by rw [hqr, div_le_iff₀ h2]; exact hfl
        have hq_gt : u < (q : ℝ) + h := by
          rw [hqr]
          have : u - 1 / 2 ^ N < (⌊u * 2 ^ N⌋₊ : ℝ) / 2 ^ N := by
            rw [lt_div_iff₀ h2, sub_mul, one_div, inv_mul_cancel₀ h2.ne']; linarith
          linarith
        have heq : e q = e u.toNNReal := by
          rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
          · congr 1; apply NNReal.eq; rw [Real.coe_toNNReal _ hu0.le]; exact hq_eq
          · apply hcon
            · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0.le]; exact hq_lt
            · rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ hu0.le]; exact hq_gt
        simp only [st, hf]
        rw [← hq, heq, sub_self, abs_zero]
    rwa [h0] at key
  -- (2) compare
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_)
    (by simpa only [mul_zero, add_zero] using hL1.add (hT.const_mul C))
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  set tN : ℝ := (⌊(r : ℝ) * 2 ^ N⌋₊ : ℝ) / 2 ^ N with htN
  have htN0 : 0 ≤ tN := by positivity
  have htNr : tN ≤ r := by rw [htN, div_le_iff₀ h2]; exact Nat.floor_le (by positivity)
  have hrtN : (r : ℝ) - tN ≤ 1 / 2 ^ N := by
    have := Nat.lt_floor_add_one ((r : ℝ) * 2 ^ N)
    have : (r : ℝ) - 1 / 2 ^ N < tN := by
      rw [htN, lt_div_iff₀ h2, sub_mul, one_div, inv_mul_cancel₀ h2.ne']; linarith
    linarith
  rw [RS_eq, Real.dist_eq, ← htN]
  have hsplit : ∫ u in (0 : ℝ)..(r : ℝ), f u = (∫ u in (0 : ℝ)..tN, f u) + ∫ u in tN..(r : ℝ), f u :=
    (intervalIntegral.integral_add_adjacent_intervals (path_ii g e he _ _) (path_ii g e he _ _)).symm
  have hA : |(∫ u in (0 : ℝ)..tN, st g N e u) - ∫ u in (0 : ℝ)..tN, f u| ≤
      ∫ u in Ioc (0 : ℝ) r, |st g N e u - f u| := by
    rw [← intervalIntegral.integral_sub (st_ii g N e _ _)
      (show IntervalIntegrable f volume 0 tN from path_ii g e he _ _),
      intervalIntegral.integral_of_le htN0]
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun u => abs_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right htNr))
    exact (((integrableOn_const (C := 2 * C) (by simp)).mono_set (fun x hx => hx))).mono'
      ((st_meas g N e).sub (path_meas g e he)).abs.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_abs]
        refine (abs_sub _ _).trans ?_
        have := gbd g (e ((⌊u * 2 ^ N⌋₊ : ℝ≥0) / 2 ^ N))
        have := gbd g (e u.toNNReal)
        simp only [st, hf]; linarith)
  have hB : |∫ u in tN..(r : ℝ), f u| ≤ C * (1 / 2 ^ N) := by
    refine (intervalIntegral.abs_integral_le_integral_abs htNr).trans ?_
    calc ∫ u in tN..(r : ℝ), |f u| ≤ ∫ _ in tN..(r : ℝ), C := by
          refine intervalIntegral.integral_mono_on htNr (path_ii g e he _ _).abs
            intervalIntegrable_const fun u _ => gbd g _
      _ = C * ((r : ℝ) - tN) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ C * (1 / 2 ^ N) := mul_le_mul_of_nonneg_left hrtN (by positivity)
  rw [hsplit]
  calc |(∫ u in (0 : ℝ)..tN, st g N e u) - ((∫ u in (0 : ℝ)..tN, f u) + ∫ u in tN..(r : ℝ), f u)|
      ≤ |(∫ u in (0 : ℝ)..tN, st g N e u) - ∫ u in (0 : ℝ)..tN, f u| + |∫ u in tN..(r : ℝ), f u| := by
        rw [show ∀ a b c : ℝ, a - (b + c) = (a - b) - c from fun a b c => by ring]
        exact abs_sub _ _
    _ ≤ _ := add_le_add hA hB

/-- shifted chain paths are regular -/
lemma reg_shift {Ω : Type} [MeasurableSpace Ω] {m : Params} {P : Measure Ω} {S : Setting Ω}
    (hS : IsSetting m P S) (ω : Ω) (s : ℝ≥0) : RegPath (fun u => S.ε (s + u) ω) := by
  refine ⟨fun t => ?_, fun T => ?_⟩
  · obtain ⟨h, hh, hc⟩ := hS.2.2.2.1.2.1 ω (s + t)
    refine ⟨h, hh, fun u h1 h2 => hc _ (add_le_add le_rfl h1) ?_⟩
    rw [add_assoc]; exact add_lt_add_of_le_of_lt le_rfl h2
  · refine ((hS.2.2.2.1.2.2.1 ω (s + T)).image (fun v => v - s)).subset ?_
    rintro t ⟨htT, hjump⟩
    refine ⟨s + t, ⟨add_le_add le_rfl htT, fun h hh => ?_⟩, add_tsub_cancel_left s t⟩
    obtain ⟨u, hu1, hu2, hne⟩ := hjump h hh
    refine ⟨s + u, add_lt_add_of_le_of_lt le_rfl hu1, ?_, hne⟩
    rw [add_assoc]; exact add_lt_add_of_le_of_lt le_rfl hu2

theorem sigsq_main {Ω : Type} [MeasurableSpace Ω] (m : Params) (P : Measure Ω) (S : Setting Ω)
    (hS : IsSetting m P S) :
    ∃ SF : (ℝ≥0 → Fin 2) → ℝ≥0 → ℝ, Measurable SF ∧
      ∀ (ω : Ω) (s r : ℝ≥0), sigSqInt m S (s + r) ω - sigSqInt m S s ω =
        SF (fun u => S.ε (s + u) ω) r := by
  set g : Fin 2 → ℝ := fun j => m.σ j ^ 2 with hg
  refine ⟨fun e r => limUnder atTop (fun N => RS g N e r), measurable_pi_lambda _ fun r =>
    (StronglyMeasurable.limUnder (fun N => (RS_meas g N r).stronglyMeasurable)).measurable, ?_⟩
  intro ω s r
  have hreg := reg_shift hS ω s
  beta_reduce
  rw [(RS_tendsto g _ hreg r).limUnder_eq]
  have hreg0 := reg_shift hS ω 0
  simp only [zero_add] at hreg0
  unfold sigSqInt
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => m.σ (S.ε u.toNNReal ω) ^ 2) volume a b :=
    fun a b => path_ii g (fun u => S.ε u ω) hreg0 a b
  rw [intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)]
  have hshift : ∫ u in (0 : ℝ)..(r : ℝ), g (S.ε (s + u.toNNReal) ω) =
      ∫ u in (0 : ℝ)..(r : ℝ), m.σ (S.ε (((s : ℝ) + u).toNNReal) ω) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun u hu => ?_
    have hu0 : 0 ≤ u := by
      rw [uIoc_of_le r.coe_nonneg] at hu; exact hu.1.le
    simp only [hg]
    congr 3
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_add, Real.coe_toNNReal _ hu0]
  rw [hshift, intervalIntegral.integral_comp_add_left
    (fun v => m.σ (S.ε v.toNNReal ω) ^ 2) (s : ℝ)]
  simp only [add_zero, NNReal.coe_add]

end MFIrrevSQ

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) :
    ∃ SF : (ℝ≥0 → Fin 2) → ℝ≥0 → ℝ, Measurable SF ∧
      ∀ (ω : Ω) (s r : ℝ≥0), sigSqInt m S (s + r) ω - sigSqInt m S s ω =
        SF (fun u => S.ε (s + u) ω) r :=
  MFIrrevSQ.sigsq_main m P S hS
