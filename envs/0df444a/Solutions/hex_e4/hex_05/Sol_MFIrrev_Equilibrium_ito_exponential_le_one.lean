-- Prove2me | solution 1 for MFIrrev.Equilibrium.ito_exponential_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:38:01.786176+00:00
-- url     : https://prove2.me/submissions/db1d0b5a-3a94-4841-b3eb-db7991f1e60e

import Mathlib
import Theorems.hex_c8.hex_09.Thm_MFIrrev_Equilibrium_step_exponential_unit_mean

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevITO
open MFIrrev.Equilibrium

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x

/-- the dyadic cell condition -/
lemma cell_disj (t : ℝ≥0) (n : ℕ) {j k : ℕ} (hjk : j < k) (u : ℝ)
    (hj : (j : ℝ) * t.val / (2 : ℝ) ^ n < u ∧ u ≤ ((j : ℝ) + 1) * t.val / (2 : ℝ) ^ n)
    (hk : (k : ℝ) * t.val / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n) : False := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have ht : (0 : ℝ) ≤ t.val := t.2
  have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have : ((j : ℝ) + 1) * t.val / (2 : ℝ) ^ n ≤ (k : ℝ) * t.val / (2 : ℝ) ^ n := by
    apply div_le_div_of_nonneg_right _ h2.le
    exact mul_le_mul_of_nonneg_right hjk' ht
  linarith [hj.2, hk.1]

lemma sv_sq {Ω : Type} (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    EthierKurtz.itoStepValue t n a u ω ^ 2 =
      ∑ k ∈ Finset.range (2 ^ n),
        if (k : ℝ) * t.val / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n
        then a k ω ^ 2 else 0 := by
  unfold EthierKurtz.itoStepValue
  by_cases h : ∃ k ∈ Finset.range (2 ^ n),
      (k : ℝ) * t.val / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n
  · obtain ⟨k0, hk0, hc⟩ := h
    have hoth : ∀ k ∈ Finset.range (2 ^ n), k ≠ k0 →
        ¬ ((k : ℝ) * t.val / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n) := by
      intro k _ hne hk
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact cell_disj t n hlt u hk hc
      · exact cell_disj t n hlt u hc hk
    rw [Finset.sum_eq_single_of_mem k0 hk0 (fun k hk hne => by rw [if_neg (hoth k hk hne)]),
      Finset.sum_eq_single_of_mem k0 hk0 (fun k hk hne => by rw [if_neg (hoth k hk hne)]),
      if_pos hc, if_pos hc]
  · push_neg at h
    rw [Finset.sum_eq_zero (fun k hk => if_neg (fun hc => (not_le.2 (h k hk hc.1)) hc.2)),
      Finset.sum_eq_zero (fun k hk => if_neg (fun hc => (not_le.2 (h k hk hc.1)) hc.2))]
    simp

lemma cell_int (t : ℝ≥0) (n : ℕ) (k : ℕ) (hk : k < 2 ^ n) (c : ℝ) :
    ∫ u in (0 : ℝ)..t, (if (k : ℝ) * t.val / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n
      then c else 0) = c * ((t : ℝ) / 2 ^ n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have ht : (0 : ℝ) ≤ t.val := t.2
  set lo := (k : ℝ) * t.val / (2 : ℝ) ^ n
  set hi := ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n
  have hlo : 0 ≤ lo := by positivity
  have hhi : hi ≤ t := by
    have hk' : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
    show ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n ≤ t.val
    rw [div_le_iff₀ h2]; nlinarith
  have hlohi : lo ≤ hi := by
    show (k : ℝ) * t.val / (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n
    apply div_le_div_of_nonneg_right _ h2.le; nlinarith
  have hfun : (fun u : ℝ => if lo < u ∧ u ≤ hi then c else 0) = (Ioc lo hi).indicator (fun _ => c) := by
    funext u; simp [Set.indicator_apply, mem_Ioc]
  rw [hfun, intervalIntegral.integral_of_le (NNReal.coe_nonneg t), integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc lo hi ∩ Ioc 0 (t : ℝ) = Ioc lo hi := by
    apply Set.inter_eq_left.2
    intro u hu; exact ⟨lt_of_le_of_lt hlo hu.1, le_trans hu.2 hhi⟩
  rw [hsub, setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]
  have : hi - lo = (t : ℝ) / 2 ^ n := by
    show ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n - (k : ℝ) * t.val / (2 : ℝ) ^ n = (t : ℝ) / 2 ^ n
    field_simp; ring_nf; rfl
  rw [this, mul_comm]

lemma cell_meas (t : ℝ≥0) (n k : ℕ) (c : ℝ) :
    Measurable fun u : ℝ => if (k : ℝ) * t.val / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n
      then c else 0 :=
  Measurable.ite (measurableSet_Ioc (a := (k : ℝ) * t.val / (2 : ℝ) ^ n)
    (b := ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n)) measurable_const measurable_const

lemma sv_meas {Ω : Type} (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) :
    Measurable fun u => EthierKurtz.itoStepValue t n a u ω := by
  unfold EthierKurtz.itoStepValue
  exact Finset.measurable_sum _ fun k _ => cell_meas t n k (a k ω)

lemma sv_bdd {Ω : Type} (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) (u : ℝ) :
    |EthierKurtz.itoStepValue t n a u ω| ≤ ∑ k ∈ Finset.range (2 ^ n), |a k ω| := by
  unfold EthierKurtz.itoStepValue
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs <;> simp

lemma sv_sq_int {Ω : Type} (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) :
    ∫ u in (0 : ℝ)..t, EthierKurtz.itoStepValue t n a u ω ^ 2 =
      ∑ k ∈ Finset.range (2 ^ n), a k ω ^ 2 * ((t : ℝ) / 2 ^ n) := by
  simp_rw [sv_sq]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k hk => cell_int t n k (Finset.mem_range.1 hk) _
  · intro k _
    refine intervalIntegrable_of_bdd (cell_meas t n k _) (a k ω ^ 2) (fun u => ?_) _ _
    split_ifs <;> simp [sq_nonneg]


lemma amgm (x y ε : ℝ) (hε : 0 < ε) : |2 * x * y| ≤ x ^ 2 / ε + ε * y ^ 2 := by
  have h1 : 0 ≤ (x - ε * y) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have h2 : 0 ≤ (x + ε * y) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have e1 : (x - ε * y) ^ 2 / ε = x ^ 2 / ε + ε * y ^ 2 - 2 * x * y := by field_simp; ring
  have e2 : (x + ε * y) ^ 2 / ε = x ^ 2 / ε + ε * y ^ 2 + 2 * x * y := by field_simp; ring
  rw [abs_le]; constructor <;> linarith

lemma sq_int_conv {f : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hfm : ∀ n, Measurable (f n)) (hfb : ∀ n, ∃ C, ∀ u, |f n u| ≤ C)
    (hhm : Measurable h) (hhb : ∃ C, ∀ u, |h u| ≤ C)
    (hlim : Tendsto (fun n => ∫ u in (0 : ℝ)..T, (f n u - h u) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..T, f n u ^ 2) atTop (𝓝 (∫ u in (0 : ℝ)..T, h u ^ 2)) := by
  obtain ⟨Ch, hCh⟩ := hhb
  have ii : ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ u, |g u| ≤ C) →
      IntervalIntegrable g volume 0 T := fun g hg ⟨C, hC⟩ =>
    intervalIntegrable_of_bdd hg C hC 0 T
  have bsq : ∀ g : ℝ → ℝ, (∃ C, ∀ u, |g u| ≤ C) → ∃ C, ∀ u, |g u ^ 2| ≤ C := by
    rintro g ⟨C, hC⟩
    refine ⟨C ^ 2, fun u => ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC u) 2
  set c := ∫ u in (0 : ℝ)..T, h u ^ 2 with hc
  have hc0 : 0 ≤ c := intervalIntegral.integral_nonneg hT fun u _ => sq_nonneg _
  -- the key estimate
  have key : ∀ n, ∀ ε : ℝ, 0 < ε →
      |(∫ u in (0 : ℝ)..T, f n u ^ 2) - c|
        ≤ (∫ u in (0 : ℝ)..T, (f n u - h u) ^ 2) * (1 + 1 / ε) + ε * c := by
    intro n ε hε
    obtain ⟨Cf, hCf⟩ := hfb n
    have hfh : ∃ C, ∀ u, |f n u - h u| ≤ C :=
      ⟨Cf + Ch, fun u => (abs_sub _ _).trans (add_le_add (hCf u) (hCh u))⟩
    have i1 : IntervalIntegrable (fun u => f n u ^ 2) volume 0 T :=
      ii _ ((hfm n).pow_const 2) (bsq _ ⟨Cf, hCf⟩)
    have i2 : IntervalIntegrable (fun u => h u ^ 2) volume 0 T :=
      ii _ (hhm.pow_const 2) (bsq _ ⟨Ch, hCh⟩)
    have i3 : IntervalIntegrable (fun u => (f n u - h u) ^ 2) volume 0 T :=
      ii (fun u => (f n u - h u) ^ 2) (((hfm n).sub hhm).pow_const 2) (bsq (fun u => f n u - h u) hfh)
    have i4 : IntervalIntegrable (fun u => 2 * (f n u - h u) * h u) volume 0 T := by
      obtain ⟨C, hC⟩ := hfh
      refine ii _ ((measurable_const.mul ((hfm n).sub hhm)).mul hhm)
        ⟨2 * C * Ch, fun u => ?_⟩
      rw [abs_mul, abs_mul, abs_two]
      have := abs_nonneg (h u); have := abs_nonneg (f n u - h u)
      have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
      nlinarith [hC u, hCh u]
    have e : (∫ u in (0 : ℝ)..T, f n u ^ 2) - c =
        ∫ u in (0 : ℝ)..T, ((f n u - h u) ^ 2 + 2 * (f n u - h u) * h u) := by
      rw [hc, ← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [e]
    refine (intervalIntegral.abs_integral_le_integral_abs hT).trans ?_
    have i5 : IntervalIntegrable (fun u => (f n u - h u) ^ 2 * (1 + 1 / ε) + ε * h u ^ 2)
        volume 0 T := (i3.mul_const _).add (i2.const_mul _)
    calc ∫ u in (0 : ℝ)..T, |(f n u - h u) ^ 2 + 2 * (f n u - h u) * h u|
        ≤ ∫ u in (0 : ℝ)..T, ((f n u - h u) ^ 2 * (1 + 1 / ε) + ε * h u ^ 2) := by
          apply intervalIntegral.integral_mono_on hT (i3.add i4).abs i5
          intro u _
          have := amgm (f n u - h u) (h u) ε hε
          have h0 := sq_nonneg (f n u - h u)
          calc |(f n u - h u) ^ 2 + 2 * (f n u - h u) * h u|
              ≤ |(f n u - h u) ^ 2| + |2 * (f n u - h u) * h u| := abs_add_le _ _
            _ ≤ (f n u - h u) ^ 2 + ((f n u - h u) ^ 2 / ε + ε * h u ^ 2) := by
                rw [abs_of_nonneg h0]; linarith
            _ = _ := by ring
      _ = _ := by
          rw [intervalIntegral.integral_add (i3.mul_const _) (i2.const_mul _),
            intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε := η / (2 * (c + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεc : ε * c < η / 2 := by
    rw [hε, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpos : 0 < 1 + 1 / ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (η / 2 / (1 + 1 / ε)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1
  have h1' : (∫ u in (0 : ℝ)..T, (f n u - h u) ^ 2) * (1 + 1 / ε) < η / 2 := by
    have := (abs_lt.1 h1).2
    rwa [lt_div_iff₀ hpos] at this
  rw [Real.dist_eq]
  have := key n ε hε0
  calc |(∫ u in (0 : ℝ)..T, f n u ^ 2) - c|
      ≤ (∫ u in (0 : ℝ)..T, (f n u - h u) ^ 2) * (1 + 1 / ε) + ε * c := this
    _ < η / 2 + η / 2 := add_lt_add h1' hεc
    _ = η := by ring

/-- right grid point `(k+1)/(n+1)` -/
noncomputable def kk (n k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) + 1) / ((n : ℝ) + 1))

/-- grid index of `t` -/
noncomputable def fl (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

lemma kk_fl_bounds (n : ℕ) (t : ℝ) :
    ((t.toNNReal : ℝ≥0) : ℝ) < kk n (fl n t) ∧
      (kk n (fl n t) : ℝ) ≤ (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl : fl n t = ⌊((n : ℝ) + 1) * (t.toNNReal : ℝ)⌋₊ := by
    unfold fl
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht]
    · rw [Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, mul_zero, Nat.floor_zero]
      exact Nat.floor_of_nonpos (by nlinarith)
  set u : ℝ := (t.toNNReal : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  have hpos : 0 ≤ (((fl n t : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  unfold kk
  rw [Real.coe_toNNReal _ hpos, hfl]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 := Nat.floor_le (mul_nonneg hn.le hu0)
  constructor
  · rw [lt_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]
    have : (u + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u + 1 := by
      field_simp
    rw [this]; linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma eps_eventually (S : Setting Ω)
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (t : ℝ) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, S.ε (kk n (fl n t)) ω = S.ε t.toNNReal ω := by
  obtain ⟨h, hh, hc⟩ := hR ω t.toNNReal
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < h from hh)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨b1, b2⟩ := kk_fl_bounds n t
  apply hc
  · exact le_of_lt (by exact_mod_cast b1)
  · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (kk n (fl n t) : ℝ) < (t.toNNReal : ℝ) + (h : ℝ) := by linarith
    exact_mod_cast this

lemma epsG_meas (S : Setting Ω) (hA : ∀ t, Measurable[S.ℱ t] (S.ε t))
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω => g (S.ε p.1.toNNReal p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => g (S.ε (kk n (fl n p.1)) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) (fun k => ?_)
      have hk : Measurable (S.ε (kk n k)) := (hA (kk n k)).mono (S.ℱ.le (kk n k)) le_rfl
      exact (measurable_of_countable g).comp hk
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2))
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eps_eventually S hR p.1 p.2] with n hn
  simp [hn]

end MFIrrevITO

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (i : Fin 2) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) ∂(Pcond P S i) ≤ 1 := by
  have hB : IsBrownianReal S.B P := hS.2.2.1
  have hchain := hS.2.2.2.1
  have hito := hS.2.2.2.2.2.2.2.1
  obtain ⟨a, ha, -, hL2, hconv⟩ := hito.2 t
  have hac : Pcond P S i ≪ P := cond_absolutelyContinuous
  -- the integrand of the Itô integral as a function of real time
  set H : ℝ → Ω → ℝ := fun u ω => m.σ (S.ε u.toNNReal ω) with hH
  have hHm : ∀ ω, Measurable fun u => H u ω := fun ω =>
    (MFIrrevITO.epsG_meas S hchain.1 hchain.2.1 m.σ).comp (measurable_id.prodMk measurable_const)
  have hHb : ∀ ω, ∃ C, ∀ u, |H u ω| ≤ C := fun ω =>
    ⟨|m.σ 0| + |m.σ 1|, fun u => by
      simp only [hH]
      rcases Fin.exists_fin_two.1 ⟨S.ε u.toNNReal ω, rfl⟩ with h | h <;> rw [h] <;>
        linarith [abs_nonneg (m.σ 0), abs_nonneg (m.σ 1)]⟩
  -- a common a.e.-convergent subsequence
  obtain ⟨ns1, hns1, hae1⟩ := hL2.exists_seq_tendsto_ae
  obtain ⟨ns2, hns2, hae2⟩ := (hconv.comp hns1.tendsto_atTop).exists_seq_tendsto_ae
  set ψ := ns1 ∘ ns2 with hψ
  have hae1' : ∀ᵐ ω ∂P, Tendsto (fun k => ∫ u in (0 : ℝ)..t.val,
      (EthierKurtz.itoStepValue t (ψ k) (a (ψ k)) u ω - H u ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [hae1] with ω hω
    exact hω.comp hns2.tendsto_atTop
  set X : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (Real.exp (EthierKurtz.itoStepSum S.B t (ψ k)
    (a (ψ k)) ω - (1 / 2) * ∑ j ∈ Finset.range (2 ^ ψ k), a (ψ k) j ω ^ 2 * ((t : ℝ) / 2 ^ ψ k)))
    with hX
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)))) := by
    filter_upwards [hae1', hae2] with ω h1 h2
    have hq : Tendsto (fun k => ∑ j ∈ Finset.range (2 ^ ψ k), a (ψ k) j ω ^ 2 * ((t : ℝ) / 2 ^ ψ k))
        atTop (𝓝 (sigSqInt m S t ω)) := by
      simp_rw [← MFIrrevITO.sv_sq_int]
      exact MFIrrevITO.sq_int_conv (f := fun k u => EthierKurtz.itoStepValue t (ψ k) (a (ψ k)) u ω)
        (h := fun u => H u ω) (NNReal.coe_nonneg t) (fun k => MFIrrevITO.sv_meas _ _ _ ω)
        (fun k => ⟨_, MFIrrevITO.sv_bdd t (ψ k) (a (ψ k)) ω⟩) (hHm ω) (hHb ω) h1
    have h3 : Tendsto (fun k => EthierKurtz.itoStepSum S.B t (ψ k) (a (ψ k)) ω) atTop
        (𝓝 (S.M t ω)) := h2
    have h4 := (h3.sub (hq.const_mul (1 / 2)))
    have h5 := (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h4
    have e : S.M t ω - 1 / 2 * sigSqInt m S t ω = S.M t ω - sigSqInt m S t ω / 2 := by ring
    rw [e] at h5
    exact h5
  have hXm : ∀ k, AEMeasurable (X k) (Pcond P S i) := by
    intro k
    have hs : AEMeasurable (EthierKurtz.itoStepSum S.B t (ψ k) (a (ψ k))) P := by
      unfold EthierKurtz.itoStepSum
      refine Finset.aemeasurable_fun_sum _ (fun j hj => ?_)
      have hj' : j < 2 ^ ψ k := Finset.mem_range.1 hj
      exact ((ha (ψ k) j hj').mono (S.ℱ.le _) le_rfl).aemeasurable.mul
        ((hB.toIsPreBrownianReal.aemeasurable _).sub (hB.toIsPreBrownianReal.aemeasurable _))
    have hq : AEMeasurable (fun ω => ∑ j ∈ Finset.range (2 ^ ψ k),
        a (ψ k) j ω ^ 2 * ((t : ℝ) / 2 ^ ψ k)) P := by
      refine Finset.aemeasurable_fun_sum _ (fun j hj => ?_)
      have hj' : j < 2 ^ ψ k := Finset.mem_range.1 hj
      exact ((((ha (ψ k) j hj').mono (S.ℱ.le _) le_rfl).pow_const 2).mul_const _).aemeasurable
    exact ((ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable
      (hs.sub (hq.const_mul _))).mono_ac hac
  have hone : ∀ k, ∫⁻ ω, X k ω ∂(Pcond P S i) = 1 := fun k =>
    step_exponential_unit_mean m P S hS i t (ψ k) (a (ψ k)) (ha (ψ k))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) ∂(Pcond P S i)
      = ∫⁻ ω, liminf (fun k => X k ω) atTop ∂(Pcond P S i) := by
        apply lintegral_congr_ae
        filter_upwards [hac.ae_le hlim] with ω hω
        exact hω.liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ ω, X k ω ∂(Pcond P S i)) atTop := lintegral_liminf_le' hXm
    _ = 1 := by simp_rw [hone]; exact liminf_const 1
