-- Prove2me | solution 1 for AvramDividend.BailOut.double_barrier_exists_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:10:38.47613+00:00
-- url     : https://prove2.me/submissions/240e94d6-648d-401d-ab3e-e97ea0c4d17d

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.BridgeAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma X_meas (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) : Measurable (Lv.X t) :=
  (Lv.adapted t).mono (𝓕.le t) le_rfl

lemma exp_sub_one_sub_le (u : ℝ) (hu : u ≤ 0) : Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
  have hd : ∀ x, HasDerivAt (fun u : ℝ => u ^ 2 / 2 - (Real.exp u - 1 - u))
      (x - (Real.exp x - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp x - 1) x := by
      exact ((Real.hasDerivAt_exp x).sub_const (1:ℝ)).sub (hasDerivAt_id x)
    exact h1.sub h2
  have hanti : Antitone (fun u : ℝ => u ^ 2 / 2 - (Real.exp u - 1 - u)) := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x; rw [(hd x).deriv]; linarith [Real.add_one_le_exp x]
  have := hanti hu
  simp only at this
  norm_num at this
  linarith

lemma laplace_le (T : LevyTriplet) (θ : ℝ) (hθ : 0 ≤ θ) :
    T.laplaceExponent θ ≤
      |T.c| * θ + (T.σ ^ 2 / 2 + (∫ y, min 1 (y ^ 2) ∂T.ν) / 2) * θ ^ 2 := by
  unfold LevyTriplet.laplaceExponent
  have hg : Integrable (fun y : ℝ => min 1 (y ^ 2)) T.ν := by
    refine ⟨(Measurable.min measurable_const (measurable_id.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact T.ν_levy
    · exact Eventually.of_forall (fun y => le_min zero_le_one (sq_nonneg y))
  have hae : ∀ᵐ y ∂T.ν, y < 0 := by
    rw [ae_iff]; convert T.ν_nonneg_support using 2; ext y; simp
  have hbound : (∫ y, (Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) ∂T.ν) ≤
      ∫ y, θ ^ 2 / 2 * min 1 (y ^ 2) ∂T.ν := by
    by_cases hint : Integrable (fun y => Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) T.ν
    · apply integral_mono_ae hint (hg.const_mul _)
      filter_upwards [hae] with y hy
      by_cases h1 : |y| < 1
      · rw [if_pos h1]
        have hy1 : y ^ 2 ≤ 1 := by nlinarith [abs_lt.1 h1]
        rw [min_eq_right hy1]
        have := exp_sub_one_sub_le (θ * y) (by nlinarith)
        nlinarith
      · rw [if_neg h1]
        have hy1 : 1 ≤ y ^ 2 := by
          push Not at h1; nlinarith [abs_nonneg y, sq_abs y]
        rw [min_eq_left hy1]
        have : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        nlinarith
    · rw [integral_undef hint]
      exact integral_nonneg (fun y => mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg y)))
  rw [integral_const_mul] at hbound
  have hc : T.c * θ ≤ |T.c| * θ := mul_le_mul_of_nonneg_right (le_abs_self _) hθ
  nlinarith

lemma chernoff [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0) (θ ε : ℝ)
    (hθ : 0 ≤ θ) :
    P {ω | ε < Lv.X h ω} ≤
      ENNReal.ofReal (Real.exp (h * Lv.triplet.laplaceExponent θ - θ * ε)) := by
  have hint : Integrable (fun ω => Real.exp (θ * Lv.X h ω)) P := by
    by_contra hni
    have := integral_undef hni
    rw [Lv.laplace h θ hθ] at this
    exact (Real.exp_pos _).ne' this
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => (Real.exp_pos (θ * Lv.X h ω)).le)) hint (Real.exp (θ * ε))
  rw [Lv.laplace h θ hθ] at hmarkov
  calc P {ω | ε < Lv.X h ω} ≤ P {ω | Real.exp (θ * ε) ≤ Real.exp (θ * Lv.X h ω)} := by
        apply measure_mono; intro ω hω; simp only [mem_setOf_eq] at *
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.le hθ)
    _ ≤ ENNReal.ofReal (Real.exp (h * Lv.triplet.laplaceExponent θ - θ * ε)) := by
        rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le, Real.exp_sub,
          le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hmarkov

lemma incr_prob (Lv : SpectrallyNegativeLevy P 𝓕) (s t : ℝ≥0) (hst : s ≤ t) (ε : ℝ) :
    P {ω | ε < Lv.X t ω - Lv.X s ω} = P {ω | ε < Lv.X (t - s) ω} := by
  have h := Lv.stationary_increments s t hst
  have m1 : Measurable (fun ω => Lv.X t ω - Lv.X s ω) := (X_meas Lv t).sub (X_meas Lv s)
  have e1 := Measure.map_apply (μ := P) m1 (measurableSet_Ioi (a := ε))
  have e2 := Measure.map_apply (μ := P) (X_meas Lv (t - s)) (measurableSet_Ioi (a := ε))
  rw [h] at e1
  rw [e1] at e2
  show P ((fun ω => Lv.X t ω - Lv.X s ω) ⁻¹' Ioi ε) = P (Lv.X (t - s) ⁻¹' Ioi ε)
  exact e2

/-- The grid event: some increment over a grid cell of mesh `T/n` exceeds `ε`. -/
def gridEvent (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) (n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range n,
    {ω | ε < Lv.X (((k + 1 : ℕ) : ℝ≥0) * T / n) ω - Lv.X ((k : ℝ≥0) * T / n) ω}

lemma gridEvent_meas (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) (n : ℕ) :
    MeasurableSet (gridEvent Lv T ε n) := by
  unfold gridEvent
  refine Finset.measurableSet_biUnion _ (fun k _ => ?_)
  exact measurableSet_lt measurable_const ((X_meas Lv _).sub (X_meas Lv _))

lemma grid_sub (T : ℝ≥0) (n k : ℕ) :
    ((k + 1 : ℕ) : ℝ≥0) * T / n - (k : ℝ≥0) * T / n = T / n := by
  apply tsub_eq_of_eq_add
  push_cast; ring

lemma gridEvent_le [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ)
    (n : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    P (gridEvent Lv T ε n) ≤
      n * ENNReal.ofReal (Real.exp ((T / n : ℝ≥0) * Lv.triplet.laplaceExponent θ - θ * ε)) := by
  unfold gridEvent
  refine (measure_biUnion_finset_le _ _).trans ?_
  have : ∀ k ∈ Finset.range n,
      P {ω | ε < Lv.X (((k + 1 : ℕ) : ℝ≥0) * T / n) ω - Lv.X ((k : ℝ≥0) * T / n) ω} ≤
      ENNReal.ofReal (Real.exp ((T / n : ℝ≥0) * Lv.triplet.laplaceExponent θ - θ * ε)) := by
    intro k _
    rw [incr_prob Lv _ _ (by gcongr; exact_mod_cast Nat.le_succ k), grid_sub]
    exact chernoff Lv _ θ ε hθ
  refine (Finset.sum_le_sum this).trans ?_
  simp

lemma tendsto_n_exp (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(ε * Real.sqrt n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
  have h3 := h2.const_mul (1 / ε ^ 2)
  rw [mul_zero] at h3
  refine h3.congr (fun n => ?_)
  simp only [Function.comp]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

lemma gridEvent_tendsto [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P (gridEvent Lv T ε n)) atTop (𝓝 0) := by
  set A := |Lv.triplet.c| with hAdef
  set B := Lv.triplet.σ ^ 2 / 2 + (∫ y, min 1 (y ^ 2) ∂Lv.triplet.ν) / 2 with hBdef
  have hB : 0 ≤ B := by
    have : 0 ≤ ∫ y, min 1 (y ^ 2) ∂Lv.triplet.ν :=
      integral_nonneg (fun y => le_min zero_le_one (sq_nonneg y))
    positivity
  set K := Real.exp ((T : ℝ) * (A + B))
  have hu : Tendsto (fun n : ℕ => ENNReal.ofReal (K * ((n : ℝ) * Real.exp (-(ε * Real.sqrt n)))))
      atTop (𝓝 0) := by
    have := (tendsto_n_exp ε hε).const_mul K
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (gridEvent_le Lv T ε n (Real.sqrt n) (Real.sqrt_nonneg _)).trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hψ := laplace_le Lv.triplet (Real.sqrt n) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith), ← hAdef, ← hBdef] at hψ
  have hexp : Real.exp (((T / n : ℝ≥0) : ℝ) * Lv.triplet.laplaceExponent (Real.sqrt n) -
      Real.sqrt n * ε) ≤ K * Real.exp (-(ε * Real.sqrt n)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hTn : ((T / n : ℝ≥0) : ℝ) = (T : ℝ) / n := by push_cast; ring
    rw [hTn]
    have hT : (0 : ℝ) ≤ T := T.2
    have key : (T : ℝ) / n * Lv.triplet.laplaceExponent (Real.sqrt n) ≤ (T : ℝ) * (A + B) := by
      have h1 : (T : ℝ) / n * Lv.triplet.laplaceExponent (Real.sqrt n) ≤
          (T : ℝ) / n * (A * Real.sqrt n + B * n) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have hA : 0 ≤ A := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hsq hA, mul_nonneg hT hA]
    linarith
  calc (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (((T / n : ℝ≥0) : ℝ) *
        Lv.triplet.laplaceExponent (Real.sqrt n) - Real.sqrt n * ε))
      = ENNReal.ofReal ((n : ℝ) * Real.exp (((T / n : ℝ≥0) : ℝ) *
        Lv.triplet.laplaceExponent (Real.sqrt n) - Real.sqrt n * ε)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc (n : ℝ) * _ ≤ (n : ℝ) * (K * Real.exp (-(ε * Real.sqrt n))) :=
              mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
          _ = _ := by ring

/-- Pathwise: a jump of size `> ε` at time `s ∈ (0, T]` is seen by the grids eventually. -/
lemma jump_eventually_mem (Lv : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (T : ℝ≥0) (ε : ℝ) (s : ℝ≥0)
    (hs0 : 0 < s) (hsT : s ≤ T) (l : ℝ)
    (hl : Tendsto (fun r => Lv.X r ω) (𝓝[<] s) (𝓝 l)) (hjump : l + ε < Lv.X s ω) :
    ∀ᶠ n : ℕ in atTop, ω ∈ gridEvent Lv T ε n := by
  have hT : (0 : ℝ) < T := lt_of_lt_of_le (by exact_mod_cast hs0) (by exact_mod_cast hsT)
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  let c : ℕ → ℝ := fun n => (s : ℝ) * n / T
  let k : ℕ → ℕ := fun n => ⌈c n⌉₊ - 1
  let tp : ℕ → ℝ≥0 := fun n => ((k n + 1 : ℕ) : ℝ≥0) * T / n
  let tm : ℕ → ℝ≥0 := fun n => ((k n : ℕ) : ℝ≥0) * T / n
  have facts : ∀ n : ℕ, 1 ≤ n →
      k n < n ∧ (s : ℝ) ≤ tp n ∧ (tp n : ℝ) ≤ s + T / n ∧ (tm n : ℝ) < s ∧
        s - T / n ≤ (tm n : ℝ) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 < c n := by positivity
    have hceil : 0 < ⌈c n⌉₊ := Nat.ceil_pos.2 hc
    have hk1 : k n + 1 = ⌈c n⌉₊ := by simp only [k]; omega
    have hle : c n ≤ ⌈c n⌉₊ := Nat.le_ceil _
    have hlt : (⌈c n⌉₊ : ℝ) < c n + 1 := Nat.ceil_lt_add_one hc.le
    have hcn : c n ≤ n := by
      simp only [c]; rw [div_le_iff₀ hT]; nlinarith [show (s : ℝ) ≤ T by exact_mod_cast hsT]
    have hceil_le : ⌈c n⌉₊ ≤ n := Nat.ceil_le.2 hcn
    have hkR : ((k n : ℕ) : ℝ) + 1 = (⌈c n⌉₊ : ℝ) := by exact_mod_cast hk1
    have htp : (tp n : ℝ) = (⌈c n⌉₊ : ℝ) * T / n := by
      simp only [tp]; push_cast; rw [← hkR]
    have htm : (tm n : ℝ) = ((⌈c n⌉₊ : ℝ) - 1) * T / n := by
      simp only [tm]; push_cast; rw [← hkR]; ring
    have hsc : (s : ℝ) = c n * T / n := by simp only [c]; field_simp
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [htp, hsc]; gcongr
    · rw [htp, hsc, ← add_div, ← add_one_mul]; gcongr
    · rw [htm, hsc]; gcongr; linarith
    · rw [htm, hsc, ← sub_div, ← sub_one_mul]; gcongr
  have hTn : Tendsto (fun n : ℕ => (T : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have htp_t : Tendsto tp atTop (𝓝[Ici s] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.tendsto_coe]
      have hup : Tendsto (fun n : ℕ => (s : ℝ) + T / n) atTop (𝓝 s) := by
        simpa using hTn.const_add (s : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.1
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.2.1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (show (s : ℝ) ≤ tp n from (facts n hn).2.1)
  have htm_t : Tendsto tm atTop (𝓝[<] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.tendsto_coe]
      have hlo : Tendsto (fun n : ℕ => (s : ℝ) - T / n) atTop (𝓝 s) := by
        simpa using hTn.const_sub (s : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.2.2.2
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.2.2.1.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (show (tm n : ℝ) < s from (facts n hn).2.2.2.1)
  have h1 : Tendsto (fun n => Lv.X (tp n) ω) atTop (𝓝 (Lv.X s ω)) :=
    (Lv.right_continuous ω s).tendsto.comp htp_t
  have h2 : Tendsto (fun n => Lv.X (tm n) ω) atTop (𝓝 l) := hl.comp htm_t
  have h3 := h1.sub h2
  have hev := h3.eventually (lt_mem_nhds (show ε < Lv.X s ω - l by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  unfold gridEvent
  simp only [mem_iUnion, Finset.mem_range, mem_setOf_eq]
  exact ⟨k n, (facts n hn1).1, hn⟩

/-- The null set of paths with a positive jump of size `> ε` in `(0, T]`. -/
def badSet (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) : Set Ω :=
  ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), gridEvent Lv T ε n

lemma badSet_meas (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) :
    MeasurableSet (badSet Lv T ε) :=
  MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => gridEvent_meas Lv T ε n

lemma badSet_null [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ)
    (hε : 0 < ε) : P (badSet Lv T ε) = 0 := by
  unfold badSet
  refine measure_iUnion_null (fun N => ?_)
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto (gridEvent_tendsto Lv T ε hε) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact measure_mono (iInter₂_subset n hn)

/-- The global null set outside of which the paths have no positive jumps. -/
def jumpSet (Lv : SpectrallyNegativeLevy P 𝓕) : Set Ω :=
  ⋃ m : ℕ, badSet Lv ((m + 1 : ℕ) : ℝ≥0) (1 / ((m : ℝ) + 1))

lemma jumpSet_meas (Lv : SpectrallyNegativeLevy P 𝓕) : MeasurableSet (jumpSet Lv) :=
  MeasurableSet.iUnion fun _ => badSet_meas Lv _ _

lemma jumpSet_null [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) :
    P (jumpSet Lv) = 0 :=
  measure_iUnion_null fun m => badSet_null Lv _ _ (by positivity)

lemma noPosJump_of_not_mem (Lv : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (hω : ω ∉ jumpSet Lv)
    (t : ℝ≥0) (l : ℝ) (ht : 0 < t) (hl : Tendsto (fun s => Lv.X s ω) (𝓝[<] t) (𝓝 l)) :
    Lv.X t ω ≤ l := by
  by_contra hcon
  push Not at hcon
  have hgap : 0 < Lv.X t ω - l := by linarith
  obtain ⟨m1, hm1⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨m2, hm2⟩ := exists_nat_gt (1 / (Lv.X t ω - l))
  set m := max m1 m2
  have hmT : t ≤ ((m + 1 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; push_cast
    have : (m1 : ℝ) ≤ m := by exact_mod_cast le_max_left m1 m2
    linarith
  have hmε : l + 1 / ((m : ℝ) + 1) < Lv.X t ω := by
    have h2 : (m2 : ℝ) ≤ m := by exact_mod_cast le_max_right m1 m2
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : 1 / ((m : ℝ) + 1) < Lv.X t ω - l := by
      rw [div_lt_iff₀ hpos]
      rw [div_lt_iff₀ hgap] at hm2
      nlinarith
    linarith
  apply hω
  unfold jumpSet badSet
  have hev := jump_eventually_mem Lv ω _ _ t ht hmT l hl hmε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩⟩

lemma laplace_eq (T : LevyTriplet) (θ : ℝ) :
    AvramDividend.Classical.laplaceExponent T.c T.σ T.ν θ = T.laplaceExponent θ := by
  unfold AvramDividend.Classical.laplaceExponent LevyTriplet.laplaceExponent
  have hres : T.ν.restrict (Iio 0) = T.ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]; convert T.ν_nonneg_support using 2; ext y; simp
  rw [hres]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  by_cases h : |y| < 1
  · have hy : y ∈ Ioo (-1:ℝ) 1 := abs_lt.1 h
    simp [h, Set.indicator_of_mem hy]
  · have hy : y ∉ Ioo (-1:ℝ) 1 := fun hy => h (abs_lt.2 hy)
    simp [h, Set.indicator_of_notMem hy]

end AvramDividend.BailOut.BridgeAux



open Set Filter Topology

namespace AvramDividend.BailOut.DBE

/-- running supremum `sup_{s ≤ t} h s` -/
noncomputable def rsup (h : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ s : Iic t, h s

lemma rsup_le {h : ℝ → ℝ} {t c : ℝ} (H : ∀ s ≤ t, h s ≤ c) : rsup h t ≤ c := by
  haveI : Nonempty (Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
  exact ciSup_le fun s => H s s.2

lemma le_rsup {h : ℝ → ℝ} {t c s : ℝ} (hb : ∀ u ≤ t, h u ≤ c) (hs : s ≤ t) : h s ≤ rsup h t :=
  le_ciSup (f := fun u : Iic t => h u) ⟨c, by rintro _ ⟨u, rfl⟩; exact hb u u.2⟩ ⟨s, hs⟩

lemma rsup_mono_t {h : ℝ → ℝ} {t t' c : ℝ} (hb : ∀ u ≤ t', h u ≤ c) (htt : t ≤ t') :
    rsup h t ≤ rsup h t' :=
  rsup_le fun s hs => le_rsup hb (hs.trans htt)

lemma rsup_mono_fun {h h' : ℝ → ℝ} {t c : ℝ} (hb : ∀ u ≤ t, h' u ≤ c)
    (hh : ∀ u ≤ t, h u ≤ h' u) : rsup h t ≤ rsup h' t :=
  rsup_le fun s hs => (hh s hs).trans (le_rsup hb hs)

lemma rsup_eq_zero {h : ℝ → ℝ} {t : ℝ} (hz : ∀ u ≤ t, h u = 0) : rsup h t = 0 :=
  le_antisymm (rsup_le fun s hs => (hz s hs).le)
    (by have := le_rsup (h := h) (c := 0) (fun u hu => (hz u hu).le) (le_refl t)
        rwa [hz t le_rfl] at this)

/-! ### A priori supersolutions -/

/-- `Super y a T`: a monotone decomposition `L - R` staying in the band `[y - a, y]` up to `T`. -/
def Super (y : ℝ → ℝ) (a T : ℝ) : Prop :=
  ∃ L R : ℝ → ℝ, Monotone L ∧ Monotone R ∧ (∀ s, 0 ≤ L s) ∧ (∀ s, 0 ≤ R s) ∧
    ∀ s ≤ T, y s - a ≤ L s - R s ∧ L s - R s ≤ y s

/-- extension of a decomposition by a constant value `c` from `s₀` on -/
noncomputable def extL (L R : ℝ → ℝ) (s₀ c : ℝ) (s : ℝ) : ℝ :=
  if s < s₀ then L s else L s₀ + max 0 (c - (L s₀ - R s₀))

noncomputable def extR (L R : ℝ → ℝ) (s₀ c : ℝ) (s : ℝ) : ℝ :=
  if s < s₀ then R s else R s₀ + max 0 ((L s₀ - R s₀) - c)

lemma ext_props {L R : ℝ → ℝ} (hL : Monotone L) (hR : Monotone R) (hL0 : ∀ s, 0 ≤ L s)
    (hR0 : ∀ s, 0 ≤ R s) (s₀ c : ℝ) :
    Monotone (extL L R s₀ c) ∧ Monotone (extR L R s₀ c) ∧ (∀ s, 0 ≤ extL L R s₀ c s) ∧
      (∀ s, 0 ≤ extR L R s₀ c s) ∧
      (∀ s, s < s₀ → extL L R s₀ c s - extR L R s₀ c s = L s - R s) ∧
      (∀ s, s₀ ≤ s → extL L R s₀ c s - extR L R s₀ c s = c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' h
    unfold extL
    split_ifs with h1 h2 h2
    · exact hL h
    · have := hL (le_of_lt h1); linarith [le_max_left 0 (c - (L s₀ - R s₀))]
    · exact absurd (lt_of_le_of_lt h h2) h1
    · exact le_rfl
  · intro s s' h
    unfold extR
    split_ifs with h1 h2 h2
    · exact hR h
    · have := hR (le_of_lt h1); linarith [le_max_left 0 ((L s₀ - R s₀) - c)]
    · exact absurd (lt_of_le_of_lt h h2) h1
    · exact le_rfl
  · intro s; unfold extL; split_ifs
    · exact hL0 s
    · linarith [hL0 s₀, le_max_left 0 (c - (L s₀ - R s₀))]
  · intro s; unfold extR; split_ifs
    · exact hR0 s
    · linarith [hR0 s₀, le_max_left 0 ((L s₀ - R s₀) - c)]
  · intro s hs; unfold extL extR; simp [hs]
  · intro s hs; unfold extL extR; simp only [not_lt.2 hs, if_false]
    rcases le_total c (L s₀ - R s₀) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma super_mono {y : ℝ → ℝ} {a T T' : ℝ} (h : Super y a T) (hT : T' ≤ T) : Super y a T' := by
  obtain ⟨L, R, h1, h2, h3, h4, h5⟩ := h
  exact ⟨L, R, h1, h2, h3, h4, fun s hs => h5 s (hs.trans hT)⟩

lemma super_ext {y : ℝ → ℝ} {a T s₀ T' c : ℝ} (h : Super y a T) (hs₀ : s₀ ≤ T)
    (hc : ∀ s, s₀ ≤ s → s ≤ T' → y s - a ≤ c ∧ c ≤ y s) : Super y a T' := by
  obtain ⟨L, R, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ext_props h1 h2 h3 h4 s₀ c
  refine ⟨_, _, e1, e2, e3, e4, fun s hs => ?_⟩
  rcases lt_or_ge s s₀ with hlt | hge
  · rw [e5 s hlt]; exact h5 s (le_of_lt (lt_of_lt_of_le hlt hs₀))
  · rw [e6 s hge]; exact hc s hge hs

theorem super_all (y : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hrc : ∀ t, ContinuousWithinAt y (Ici t) t)
    (hll : ∀ t, ∃ l, Tendsto y (𝓝[<] t) (𝓝 l))
    (hneg : ∀ t < 0, 0 ≤ y t ∧ y t ≤ a) : ∀ T, Super y a T := by
  have hnegS : ∀ T < 0, Super y a T := by
    intro T hT
    refine ⟨fun _ => 0, fun _ => 0, monotone_const, monotone_const, fun _ => le_rfl,
      fun _ => le_rfl, fun s hs => ?_⟩
    have := hneg s (lt_of_le_of_lt hs hT)
    constructor <;> simp <;> linarith
  by_contra hcon
  push Not at hcon
  set S := {T : ℝ | ¬ Super y a T} with hSdef
  have hSne : S.Nonempty := hcon
  have hSbdd : BddBelow S := ⟨0, fun T hT => by
    by_contra h; push Not at h; exact hT (hnegS T h)⟩
  set T₀ := sInf S with hT₀
  have hbelow : ∀ s < T₀, Super y a s := by
    intro s hs; by_contra h
    exact absurd (csInf_le hSbdd h) (not_le.2 hs)
  -- Super at T₀ via left limit
  have hT₀S : Super y a T₀ := by
    obtain ⟨l, hl⟩ := hll T₀
    obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.1 hl (a / 2) (by linarith)
    have h1 : Super y a (T₀ - δ / 2) := hbelow _ (by linarith)
    have h2 : Super y a (T₀ - δ / 2) := super_ext (s₀ := T₀ - δ / 2) (c := l - a / 2) h1 le_rfl
      (fun s hs1 hs2 => by
        have := hδb (show s < T₀ by linarith) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith)
    -- extend with constant `l - a/2` on `[T₀ - δ/2, T₀)` and `y T₀ - a/2` from `T₀`
    obtain ⟨L, R, e1, e2, e3, e4, e5⟩ := h1
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ext_props e1 e2 e3 e4 (T₀ - δ / 2) (l - a / 2)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ext_props f1 f2 f3 f4 T₀ (y T₀ - a / 2)
    refine ⟨_, _, g1, g2, g3, g4, fun s hs => ?_⟩
    rcases lt_or_eq_of_le hs with hlt | heq
    · rw [g5 s hlt]
      rcases lt_or_ge s (T₀ - δ / 2) with h3 | h3
      · rw [f5 s h3]; exact e5 s h3.le
      · rw [f6 s h3]
        have := hδb (show s < T₀ from hlt)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith
    · rw [g6 s heq.ge, heq]; constructor <;> linarith
  -- extension to the right
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hrc T₀) (a / 2) (by linarith)
  have hright : ∀ T, T < T₀ + δ → Super y a T := by
    intro T hT
    rcases lt_or_ge T T₀ with h | h
    · exact hbelow T h
    · exact super_ext (s₀ := T₀) (c := y T₀ - a / 2) hT₀S le_rfl (fun s hs1 hs2 => by
        have := hδb (show s ∈ Ici T₀ from hs1)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith)
  obtain ⟨T, hTS, hTlt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < T₀ + δ by linarith)
  exact hTS (hright T hTlt)

/-! ### Monotone iteration -/

noncomputable def updL (y : ℝ → ℝ) (a : ℝ) (R : ℝ → ℝ) : ℝ → ℝ :=
  rsup (fun s => max 0 (y s + R s - a))

noncomputable def updR (y : ℝ → ℝ) (L : ℝ → ℝ) : ℝ → ℝ :=
  rsup (fun s => max 0 (L s - y s))

noncomputable def iter (y : ℝ → ℝ) (a : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => 0, updR y (fun _ => 0))
  | n + 1 => (updL y a (iter y a n).2, updR y (updL y a (iter y a n).2))

lemma iter_snd (y : ℝ → ℝ) (a : ℝ) (n : ℕ) : (iter y a n).2 = updR y (iter y a n).1 := by
  cases n <;> rfl

lemma iter_fst_succ (y : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    (iter y a (n + 1)).1 = updL y a (iter y a n).2 := rfl

lemma updL_le {y : ℝ → ℝ} {a T : ℝ} {L' R' R : ℝ → ℝ} (hL' : Monotone L') (hL0 : ∀ s, 0 ≤ L' s)
    (hband : ∀ s ≤ T, y s - a ≤ L' s - R' s) (hR : ∀ s ≤ T, R s ≤ R' s) {t : ℝ} (ht : t ≤ T) :
    0 ≤ updL y a R t ∧ updL y a R t ≤ L' t := by
  have hb : ∀ u ≤ t, max 0 (y u + R u - a) ≤ L' t := by
    intro u hu
    have h1 := hband u (hu.trans ht); have h2 := hR u (hu.trans ht)
    exact max_le (hL0 t) (by linarith [hL' hu])
  exact ⟨(le_max_left _ _).trans (le_rsup hb le_rfl), rsup_le hb⟩

lemma updR_le {y : ℝ → ℝ} {T : ℝ} {L' R' L : ℝ → ℝ} (hR' : Monotone R') (hR0 : ∀ s, 0 ≤ R' s)
    (hband : ∀ s ≤ T, L' s - R' s ≤ y s) (hL : ∀ s ≤ T, L s ≤ L' s) {t : ℝ} (ht : t ≤ T) :
    0 ≤ updR y L t ∧ updR y L t ≤ R' t := by
  have hb : ∀ u ≤ t, max 0 (L u - y u) ≤ R' t := by
    intro u hu
    have h1 := hband u (hu.trans ht); have h2 := hL u (hu.trans ht)
    exact max_le (hR0 t) (by linarith [hR' hu])
  exact ⟨(le_max_left _ _).trans (le_rsup hb le_rfl), rsup_le hb⟩

lemma iter_bound {y : ℝ → ℝ} {a T : ℝ} {L' R' : ℝ → ℝ} (hL' : Monotone L') (hR' : Monotone R')
    (hL0 : ∀ s, 0 ≤ L' s) (hR0 : ∀ s, 0 ≤ R' s)
    (hband : ∀ s ≤ T, y s - a ≤ L' s - R' s ∧ L' s - R' s ≤ y s) (n : ℕ) :
    ∀ t ≤ T, (0 ≤ (iter y a n).1 t ∧ (iter y a n).1 t ≤ L' t) ∧
      (0 ≤ (iter y a n).2 t ∧ (iter y a n).2 t ≤ R' t) := by
  induction n with
  | zero =>
    intro t ht
    refine ⟨⟨le_rfl, hL0 t⟩, ?_⟩
    exact updR_le hR' hR0 (fun s hs => (hband s hs).2) (fun s _ => hL0 s) ht
  | succ n ih =>
    have h1 : ∀ t ≤ T, 0 ≤ (iter y a (n + 1)).1 t ∧ (iter y a (n + 1)).1 t ≤ L' t :=
      fun t ht => updL_le hL' hL0 (fun s hs => (hband s hs).1) (fun s hs => (ih s hs).2.2) ht
    intro t ht
    refine ⟨h1 t ht, ?_⟩
    rw [iter_snd]
    exact updR_le hR' hR0 (fun s hs => (hband s hs).2) (fun s hs => (h1 s hs).2) ht

section Limits

variable (y : ℝ → ℝ) (a : ℝ)

/-- hypotheses on the input path -/
structure PathHyp : Prop where
  pos : 0 < a
  rc : ∀ t, ContinuousWithinAt y (Ici t) t
  ll : ∀ t, ∃ l, Tendsto y (𝓝[<] t) (𝓝 l)
  neg : ∀ t < 0, 0 ≤ y t ∧ y t ≤ a

variable {y a}

lemma PathHyp.super (hy : PathHyp y a) (T : ℝ) : Super y a T :=
  super_all y a hy.pos hy.rc hy.ll hy.neg T

/-- uniform bounds on the iterates up to time `T` -/
lemma PathHyp.bounds (hy : PathHyp y a) (T : ℝ) : ∃ L' R' : ℝ → ℝ, Monotone L' ∧ Monotone R' ∧
    (∀ n, ∀ t ≤ T, (0 ≤ (iter y a n).1 t ∧ (iter y a n).1 t ≤ L' t) ∧
      (0 ≤ (iter y a n).2 t ∧ (iter y a n).2 t ≤ R' t)) ∧
    (∀ s ≤ T, y s - a ≤ L' s - R' s ∧ L' s - R' s ≤ y s) ∧ (∀ s, 0 ≤ L' s) ∧ (∀ s, 0 ≤ R' s) := by
  obtain ⟨L', R', h1, h2, h3, h4, h5⟩ := hy.super T
  exact ⟨L', R', h1, h2, fun n => iter_bound h1 h2 h3 h4 h5 n, h5, h3, h4⟩

lemma iter_mono (hy : PathHyp y a) (n : ℕ) (t : ℝ) :
    (iter y a n).1 t ≤ (iter y a (n + 1)).1 t ∧ (iter y a n).2 t ≤ (iter y a (n + 1)).2 t := by
  obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := hy.bounds t
  induction n with
  | zero =>
    refine ⟨(hb 1 t le_rfl).1.1, ?_⟩
    rw [iter_snd y a 1]
    show updR y (fun _ => 0) t ≤ _
    refine rsup_mono_fun (c := R' t) (fun u hu => ?_) (fun u hu => ?_)
    · have h1 := (hb 1 u hu).1.2; have h2 := (hband u hu).2
      exact max_le (hR0 t) (by linarith [hR' hu])
    · exact max_le_max le_rfl (by linarith [(hb 1 u hu).1.1])
  | succ n ih =>
    -- we need monotonicity at all times `u ≤ t`, so redo the induction pointwise
    have key : ∀ m : ℕ, ∀ u ≤ t, (iter y a m).1 u ≤ (iter y a (m + 1)).1 u ∧
        (iter y a m).2 u ≤ (iter y a (m + 1)).2 u := by
      intro m
      induction m with
      | zero =>
        intro u hu
        refine ⟨(hb 1 u hu).1.1, ?_⟩
        rw [iter_snd y a 1]
        show updR y (fun _ => 0) u ≤ _
        refine rsup_mono_fun (c := R' u) (fun v hv => ?_) (fun v hv => ?_)
        · have h1 := (hb 1 v (hv.trans hu)).1.2; have h2 := (hband v (hv.trans hu)).2
          exact max_le (hR0 u) (by linarith [hR' hv])
        · exact max_le_max le_rfl (by linarith [(hb 1 v (hv.trans hu)).1.1])
      | succ m ihm =>
        have hfst : ∀ u ≤ t, (iter y a (m + 1)).1 u ≤ (iter y a (m + 2)).1 u := by
          intro u hu
          rw [iter_fst_succ, iter_fst_succ]
          refine rsup_mono_fun (c := L' u) (fun v hv => ?_) (fun v hv => ?_)
          · have h1 := (hb (m + 1) v (hv.trans hu)).2.2; have h2 := (hband v (hv.trans hu)).1
            exact max_le (hL0 u) (by linarith [hL' hv])
          · exact max_le_max le_rfl (by linarith [(ihm v (hv.trans hu)).2])
        intro u hu
        refine ⟨hfst u hu, ?_⟩
        rw [iter_snd y a (m + 1), iter_snd y a (m + 2)]
        refine rsup_mono_fun (c := R' u) (fun v hv => ?_) (fun v hv => ?_)
        · have h1 := (hb (m + 2) v (hv.trans hu)).1.2; have h2 := (hband v (hv.trans hu)).2
          exact max_le (hR0 u) (by linarith [hR' hv])
        · exact max_le_max le_rfl (by linarith [hfst v (hv.trans hu)])
    exact key (n + 1) t le_rfl

/-- the limit dividend regulator (right-continuous version) -/
noncomputable def Lst (y : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ := ⨆ n, (iter y a n).1 t
/-- the limit injection regulator -/
noncomputable def Rst (y : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ := ⨆ n, (iter y a n).2 t

lemma bdd_fst (hy : PathHyp y a) (t : ℝ) : BddAbove (range fun n => (iter y a n).1 t) := by
  obtain ⟨L', R', -, -, hb, -⟩ := hy.bounds t
  exact ⟨L' t, by rintro _ ⟨n, rfl⟩; exact (hb n t le_rfl).1.2⟩

lemma bdd_snd (hy : PathHyp y a) (t : ℝ) : BddAbove (range fun n => (iter y a n).2 t) := by
  obtain ⟨L', R', -, -, hb, -⟩ := hy.bounds t
  exact ⟨R' t, by rintro _ ⟨n, rfl⟩; exact (hb n t le_rfl).2.2⟩

lemma le_Lst (hy : PathHyp y a) (n : ℕ) (t : ℝ) : (iter y a n).1 t ≤ Lst y a t :=
  le_ciSup (bdd_fst hy t) n

lemma le_Rst (hy : PathHyp y a) (n : ℕ) (t : ℝ) : (iter y a n).2 t ≤ Rst y a t :=
  le_ciSup (bdd_snd hy t) n

lemma Lst_le (hy : PathHyp y a) {T : ℝ} {L' R' : ℝ → ℝ}
    (hb : ∀ n, ∀ t ≤ T, (0 ≤ (iter y a n).1 t ∧ (iter y a n).1 t ≤ L' t) ∧
      (0 ≤ (iter y a n).2 t ∧ (iter y a n).2 t ≤ R' t)) {t : ℝ} (ht : t ≤ T) :
    Lst y a t ≤ L' t ∧ Rst y a t ≤ R' t :=
  ⟨ciSup_le fun n => (hb n t ht).1.2, ciSup_le fun n => (hb n t ht).2.2⟩

lemma Lst_nonneg (hy : PathHyp y a) (t : ℝ) : 0 ≤ Lst y a t := le_Lst hy 0 t

lemma Rst_nonneg (hy : PathHyp y a) (t : ℝ) : 0 ≤ Rst y a t :=
  (by obtain ⟨L', R', -, -, hb, -⟩ := hy.bounds t; exact (hb 0 t le_rfl).2.1 :
    0 ≤ (iter y a 0).2 t).trans (le_Rst hy 0 t)

/-- abstract fixed point equations -/
structure FP (y : ℝ → ℝ) (a : ℝ) (F G : ℝ → ℝ) : Prop where
  hF : ∀ t, F t = rsup (fun s => max 0 (y s + G s - a)) t
  hG : ∀ t, G t = rsup (fun s => max 0 (F s - y s)) t
  bF : ∀ t, ∃ c, ∀ s ≤ t, max 0 (y s + G s - a) ≤ c
  bG : ∀ t, ∃ c, ∀ s ≤ t, max 0 (F s - y s) ≤ c

theorem fp_Lst (hy : PathHyp y a) : FP y a (Lst y a) (Rst y a) := by
  have bF : ∀ t, ∃ c, ∀ s ≤ t, max 0 (y s + Rst y a s - a) ≤ c := by
    intro t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := hy.bounds t
    refine ⟨L' t, fun s hs => max_le (hL0 t) ?_⟩
    have h1 := (Lst_le hy hb hs).2; have h2 := (hband s hs).1
    linarith [hL' hs]
  have bG : ∀ t, ∃ c, ∀ s ≤ t, max 0 (Lst y a s - y s) ≤ c := by
    intro t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := hy.bounds t
    refine ⟨R' t, fun s hs => max_le (hR0 t) ?_⟩
    have h1 := (Lst_le hy hb hs).1; have h2 := (hband s hs).2
    linarith [hR' hs]
  refine ⟨fun t => ?_, fun t => ?_, bF, bG⟩
  · obtain ⟨c, hc⟩ := bF t
    apply le_antisymm
    · refine ciSup_le fun n => ?_
      cases n with
      | zero => exact (le_max_left _ _).trans (le_rsup hc le_rfl)
      | succ n =>
        rw [iter_fst_succ]
        exact rsup_mono_fun hc fun u _ => max_le_max le_rfl (by linarith [le_Rst hy n u])
    · refine rsup_le fun s hs => max_le (Lst_nonneg hy t) ?_
      have : Rst y a s ≤ Lst y a t - y s + a := by
        refine ciSup_le fun n => ?_
        have h1 : max 0 (y s + (iter y a n).2 s - a) ≤ (iter y a (n + 1)).1 t := by
          rw [iter_fst_succ]
          obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := hy.bounds t
          unfold updL
          refine le_rsup (h := fun u => max 0 (y u + (iter y a n).2 u - a)) (c := L' t)
            (fun u hu => max_le (hL0 t) ?_) hs
          have h1 := (hb n u hu).2.2; have h2 := (hband u hu).1
          linarith [hL' hu]
        linarith [le_max_right 0 (y s + (iter y a n).2 s - a), le_Lst hy (n + 1) t]
      linarith
  · obtain ⟨c, hc⟩ := bG t
    apply le_antisymm
    · refine ciSup_le fun n => ?_
      rw [iter_snd]
      exact rsup_mono_fun hc fun u _ => max_le_max le_rfl (by linarith [le_Lst hy n u])
    · refine rsup_le fun s hs => max_le (Rst_nonneg hy t) ?_
      have : Lst y a s ≤ Rst y a t + y s := by
        refine ciSup_le fun n => ?_
        have h1 : max 0 ((iter y a n).1 s - y s) ≤ (iter y a n).2 t := by
          rw [iter_snd]
          obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := hy.bounds t
          unfold updR
          refine le_rsup (h := fun u => max 0 ((iter y a n).1 u - y u)) (c := R' t)
            (fun u hu => max_le (hR0 t) ?_) hs
          have h1 := (hb n u hu).1.2; have h2 := (hband u hu).2
          linarith [hR' hu]
        linarith [le_max_right 0 ((iter y a n).1 s - y s), le_Rst hy n t]
      linarith

lemma iter_neg (hy : PathHyp y a) (n : ℕ) : ∀ t < 0, (iter y a n).1 t = 0 ∧ (iter y a n).2 t = 0 := by
  have hR : ∀ L : ℝ → ℝ, ∀ t < 0, (∀ s < 0, L s = 0) → updR y L t = 0 := by
    intro L t ht hL
    exact rsup_eq_zero fun u hu => by
      rw [hL u (lt_of_le_of_lt hu ht)]; have := hy.neg u (lt_of_le_of_lt hu ht)
      exact max_eq_left (by linarith)
  have hLu : ∀ R : ℝ → ℝ, ∀ t < 0, (∀ s < 0, R s = 0) → updL y a R t = 0 := by
    intro R t ht hR'
    exact rsup_eq_zero fun u hu => by
      rw [hR' u (lt_of_le_of_lt hu ht)]; have := hy.neg u (lt_of_le_of_lt hu ht)
      exact max_eq_left (by linarith)
  induction n with
  | zero => intro t ht; exact ⟨rfl, hR _ t ht fun _ _ => rfl⟩
  | succ n ih =>
    have h1 : ∀ t < 0, (iter y a (n + 1)).1 t = 0 := fun t ht =>
      hLu _ t ht fun s hs => (ih s hs).2
    intro t ht
    refine ⟨h1 t ht, ?_⟩
    rw [iter_snd]; exact hR _ t ht h1

lemma Lst_neg (hy : PathHyp y a) {t : ℝ} (ht : t < 0) : Lst y a t = 0 := by
  unfold Lst; simp [fun n => (iter_neg hy n t ht).1]

lemma Rst_neg (hy : PathHyp y a) {t : ℝ} (ht : t < 0) : Rst y a t = 0 := by
  unfold Rst; simp [fun n => (iter_neg hy n t ht).2]

end Limits

end AvramDividend.BailOut.DBE



open Set Filter Topology Function MeasureTheory

namespace AvramDividend.BailOut.DBE

variable {y : ℝ → ℝ} {a : ℝ} {F G : ℝ → ℝ}

namespace FP

variable (h : FP y a F G)
include h

lemma termF_le {t s : ℝ} (hs : s ≤ t) : max 0 (y s + G s - a) ≤ F t := by
  obtain ⟨c, hc⟩ := h.bF t; rw [h.hF t]; exact le_rsup hc hs

lemma termG_le {t s : ℝ} (hs : s ≤ t) : max 0 (F s - y s) ≤ G t := by
  obtain ⟨c, hc⟩ := h.bG t; rw [h.hG t]; exact le_rsup hc hs

lemma F_nonneg (t : ℝ) : 0 ≤ F t := (le_max_left _ _).trans (h.termF_le (le_refl t))

lemma G_nonneg (t : ℝ) : 0 ≤ G t := (le_max_left _ _).trans (h.termG_le (le_refl t))

lemma monoF : Monotone F := fun t t' htt => by
  rw [h.hF t, h.hF t']; obtain ⟨c, hc⟩ := h.bF t'; exact rsup_mono_t hc htt

lemma monoG : Monotone G := fun t t' htt => by
  rw [h.hG t, h.hG t']; obtain ⟨c, hc⟩ := h.bG t'; exact rsup_mono_t hc htt

lemma V_le (t : ℝ) : y t - F t + G t ≤ a := by
  linarith [le_max_right 0 (y t + G t - a), h.termF_le (le_refl t)]

lemma V_nonneg (t : ℝ) : 0 ≤ y t - F t + G t := by
  linarith [le_max_right 0 (F t - y t), h.termG_le (le_refl t)]

lemma leftLimF_nonneg (t : ℝ) : 0 ≤ leftLim F t :=
  (h.F_nonneg (t - 1)).trans (h.monoF.le_leftLim (by linarith))

lemma leftLimG_nonneg (t : ℝ) : 0 ≤ leftLim G t :=
  (h.G_nonneg (t - 1)).trans (h.monoG.le_leftLim (by linarith))

lemma jumpF {t : ℝ} (hlt : leftLim F t < F t) : y t - F t + G t = a := by
  have h1 : F t ≤ max (leftLim F t) (max 0 (y t + G t - a)) := by
    have e := h.hF t
    rw [e]
    refine rsup_le fun s hs => ?_
    rcases lt_or_eq_of_le hs with hlt' | rfl
    · exact le_max_of_le_left ((h.termF_le (le_refl s)).trans (h.monoF.le_leftLim hlt'))
    · exact le_max_right _ _
  have h0 := h.leftLimF_nonneg t
  have h2 : F t ≤ y t + G t - a := by
    rcases le_total (leftLim F t) (max 0 (y t + G t - a)) with hc | hc
    · rw [max_eq_right hc] at h1
      rcases le_total 0 (y t + G t - a) with hd | hd
      · rwa [max_eq_right hd] at h1
      · rw [max_eq_left hd] at h1; linarith
    · rw [max_eq_left hc] at h1; linarith
  linarith [h.V_le t]

lemma jumpG {t : ℝ} (hlt : leftLim G t < G t) : y t - F t + G t = 0 := by
  have h1 : G t ≤ max (leftLim G t) (max 0 (F t - y t)) := by
    have e := h.hG t
    rw [e]
    refine rsup_le fun s hs => ?_
    rcases lt_or_eq_of_le hs with hlt' | rfl
    · exact le_max_of_le_left ((h.termG_le (le_refl s)).trans (h.monoG.le_leftLim hlt'))
    · exact le_max_right _ _
  have h0 := h.leftLimG_nonneg t
  have h2 : G t ≤ F t - y t := by
    rcases le_total (leftLim G t) (max 0 (F t - y t)) with hc | hc
    · rw [max_eq_right hc] at h1
      rcases le_total 0 (F t - y t) with hd | hd
      · rwa [max_eq_right hd] at h1
      · rw [max_eq_left hd] at h1; linarith
    · rw [max_eq_left hc] at h1; linarith
  linarith [h.V_nonneg t]

lemma claimA {t : ℝ} (hrc : ContinuousWithinAt y (Ici t) t) :
    rightLim F t ≤ max (F t) (y t + rightLim G t - a) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 hrc (ε / 3) (by positivity)
  have hev : ∀ᶠ s in 𝓝[>] t, G s < rightLim G t + ε / 3 :=
    (h.monoG.tendsto_rightLim t).eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT (show t < t + δ by linarith))).exists
  have hFs : F s ≤ max (F t) (y t + rightLim G t - a + 2 * ε / 3) := by
    rw [h.hF s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termF_le (le_refl u)).trans (h.monoF hut))
    · apply max_le
      · exact le_max_of_le_left (h.F_nonneg t)
      · have h1 : y u < y t + ε / 3 := by
          have := hδb (show u ∈ Ici t from hut.le)
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs2.2])
          rw [Real.dist_eq, abs_lt] at this; linarith
        have h2 : G u ≤ G s := h.monoG hu
        exact le_max_of_le_right (by linarith)
  have h3 : rightLim F t ≤ F s := h.monoF.rightLim_le hs2.1
  have h4 : max (F t) (y t + rightLim G t - a + 2 * ε / 3) ≤
      max (F t) (y t + rightLim G t - a) + 2 * ε / 3 :=
    max_le (by linarith [le_max_left (F t) (y t + rightLim G t - a)])
      (by linarith [le_max_right (F t) (y t + rightLim G t - a)])
  linarith

lemma claimB {t : ℝ} (hrc : ContinuousWithinAt y (Ici t) t) :
    rightLim G t ≤ max (G t) (rightLim F t - y t) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 hrc (ε / 3) (by positivity)
  have hev : ∀ᶠ s in 𝓝[>] t, F s < rightLim F t + ε / 3 :=
    (h.monoF.tendsto_rightLim t).eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT (show t < t + δ by linarith))).exists
  have hGs : G s ≤ max (G t) (rightLim F t - y t + 2 * ε / 3) := by
    rw [h.hG s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termG_le (le_refl u)).trans (h.monoG hut))
    · apply max_le
      · exact le_max_of_le_left (h.G_nonneg t)
      · have h1 : y t - ε / 3 < y u := by
          have := hδb (show u ∈ Ici t from hut.le)
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs2.2])
          rw [Real.dist_eq, abs_lt] at this; linarith
        have h2 : F u ≤ F s := h.monoF hu
        exact le_max_of_le_right (by linarith)
  have h3 : rightLim G t ≤ G s := h.monoG.rightLim_le hs2.1
  have h4 : max (G t) (rightLim F t - y t + 2 * ε / 3) ≤
      max (G t) (rightLim F t - y t) + 2 * ε / 3 :=
    max_le (by linarith [le_max_left (G t) (rightLim F t - y t)])
      (by linarith [le_max_right (G t) (rightLim F t - y t)])
  linarith

lemma rightLim_eq (ha : 0 < a) {t : ℝ} (hrc : ContinuousWithinAt y (Ici t) t) :
    rightLim F t = F t ∧ rightLim G t = G t := by
  have hA := h.claimA hrc
  have hB := h.claimB hrc
  have hF1 : F t ≤ rightLim F t := h.monoF.le_rightLim le_rfl
  have hG1 : G t ≤ rightLim G t := h.monoG.le_rightLim le_rfl
  have hband := h.V_le t
  have hband2 := h.V_nonneg t
  have hFeq : rightLim F t ≤ F t := by
    by_contra hc
    push Not at hc
    have hA' : rightLim F t ≤ y t + rightLim G t - a := by
      rcases le_total (F t) (y t + rightLim G t - a) with hd | hd
      · rwa [max_eq_right hd] at hA
      · rw [max_eq_left hd] at hA; linarith
    rcases lt_or_ge (G t) (rightLim G t) with hg | hg
    · have hB' : rightLim G t ≤ rightLim F t - y t := by
        rcases le_total (G t) (rightLim F t - y t) with hd | hd
        · rwa [max_eq_right hd] at hB
        · rw [max_eq_left hd] at hB; linarith
      linarith
    · linarith
  refine ⟨le_antisymm hFeq hF1, le_antisymm ?_ hG1⟩
  by_contra hc
  push Not at hc
  have hB' : rightLim G t ≤ rightLim F t - y t := by
    rcases le_total (G t) (rightLim F t - y t) with hd | hd
    · rwa [max_eq_right hd] at hB
    · rw [max_eq_left hd] at hB; linarith
  have : rightLim F t = F t := le_antisymm hFeq hF1
  linarith

lemma rcF (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) (t : ℝ) :
    ContinuousWithinAt F (Ici t) t :=
  continuousWithinAt_Ioi_iff_Ici.1
    (h.monoF.continuousWithinAt_Ioi_iff_rightLim_eq.2 (h.rightLim_eq ha (hrc t)).1)

lemma rcG (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) (t : ℝ) :
    ContinuousWithinAt G (Ici t) t :=
  continuousWithinAt_Ioi_iff_Ici.1
    (h.monoG.continuousWithinAt_Ioi_iff_rightLim_eq.2 (h.rightLim_eq ha (hrc t)).2)

/-- at a time without upward jump of `y`, the dividend regulator is continuous -/
lemma leftLimF_eq (ha : 0 < a) {t l : ℝ} (hl : Tendsto y (𝓝[<] t) (𝓝 l)) (hj : y t ≤ l) :
    leftLim F t = F t := by
  by_contra hne
  have hlt : leftLim F t < F t := lt_of_le_of_ne (h.monoF.leftLim_le le_rfl) hne
  have hV := h.jumpF hlt
  have hVl : l - leftLim F t + leftLim G t ≤ a := by
    have ht : Tendsto (fun s => y s - F s + G s) (𝓝[<] t) (𝓝 (l - leftLim F t + leftLim G t)) :=
      (hl.sub (h.monoF.tendsto_leftLim t)).add (h.monoG.tendsto_leftLim t)
    exact le_of_tendsto ht (Eventually.of_forall fun s => h.V_le s)
  rcases lt_or_eq_of_le (h.monoG.leftLim_le (le_refl t)) with hg | hg
  · have := h.jumpG hg; linarith
  · rw [hg] at hVl; linarith

lemma rcV (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) (t : ℝ) :
    ContinuousWithinAt (fun s => y s - F s + G s) (Ici t) t :=
  ((hrc t).sub (h.rcF ha hrc t)).add (h.rcG ha hrc t)

lemma constF (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) {t : ℝ}
    (hV : y t - F t + G t < a) : ∃ δ > 0, ∀ s ∈ Ico t (t + δ), F s = F t := by
  set ε := (a - (y t - F t + G t)) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.rcV ha hrc t) ε hεpos
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hFs : F s ≤ max (F t) (F s - ε) := by
    conv_lhs => rw [h.hF s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termF_le (le_refl u)).trans (h.monoF hut))
    · apply max_le
      · exact le_max_of_le_left (h.F_nonneg t)
      · have h1 := hδb (show u ∈ Ici t from hut.le)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])
        rw [Real.dist_eq, abs_lt] at h1
        have h2 : F u ≤ F s := h.monoF hu
        exact le_max_of_le_right (by linarith)
  have h3 : F s ≤ F t := by
    rcases le_total (F t) (F s - ε) with hd | hd
    · rw [max_eq_right hd] at hFs; linarith
    · rwa [max_eq_left hd] at hFs
  exact le_antisymm h3 (h.monoF hs.1)

lemma constG (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) {t : ℝ}
    (hV : 0 < y t - F t + G t) : ∃ δ > 0, ∀ s ∈ Ico t (t + δ), G s = G t := by
  set ε := (y t - F t + G t) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.rcV ha hrc t) ε hεpos
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hGs : G s ≤ max (G t) (G s - ε) := by
    conv_lhs => rw [h.hG s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termG_le (le_refl u)).trans (h.monoG hut))
    · apply max_le
      · exact le_max_of_le_left (h.G_nonneg t)
      · have h1 := hδb (show u ∈ Ici t from hut.le)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])
        rw [Real.dist_eq, abs_lt] at h1
        have h2 : G u ≤ G s := h.monoG hu
        exact le_max_of_le_right (by linarith)
  have h3 : G s ≤ G t := by
    rcases le_total (G t) (G s - ε) with hd | hd
    · rw [max_eq_right hd] at hGs; linarith
    · rwa [max_eq_left hd] at hGs
  exact le_antisymm h3 (h.monoG hs.1)

end FP

/-! ### Stieltjes measures vanish on sets of local right-constancy -/

theorem stieltjes_null (g : StieltjesFunction ℝ) (U : Set ℝ)
    (hU : ∀ t ∈ U, leftLim g t = g t ∧ ∃ δ > 0, ∀ s ∈ Ico t (t + δ), g s = g t) :
    g.measure U = 0 := by
  choose! δ hδ hconst using fun t ht => (hU t ht).2
  set O := ⋃ t ∈ U, Ioo t (t + δ t) with hO
  have hIoo : ∀ t ∈ U, g.measure (Ioo t (t + δ t)) = 0 := by
    intro t ht
    rw [StieltjesFunction.measure_Ioo]
    have hl : leftLim g (t + δ t) = g t := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show t < t + δ t by linarith [hδ t ht])] with s hs
      exact (hconst t ht s ⟨hs.1.le, hs.2⟩).symm
    rw [hl, sub_self, ENNReal.ofReal_zero]
  have hOnull : g.measure O = 0 := by
    apply measure_null_of_locally_null
    intro x hx
    rw [hO, mem_iUnion₂] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    exact ⟨Ioo t (t + δ t), mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hxt), hIoo t ht⟩
  set E := U \ O with hE
  have hpd : E.PairwiseDisjoint fun t => Ioo t (t + δ t) := by
    intro t ht t' ht' hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu hu'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ht'.2 (mem_biUnion ht.1 ⟨hlt, by linarith [hu.2, hu'.1]⟩)
    · exact ht.2 (mem_biUnion ht'.1 ⟨hlt, by linarith [hu.1, hu'.2]⟩)
  have hEc : E.Countable := hpd.countable_of_Ioo fun t ht => by linarith [hδ t ht.1]
  have hEnull : g.measure E = 0 := by
    have : E = ⋃ t ∈ E, ({t} : Set ℝ) := by simp
    rw [this, measure_biUnion_null_iff hEc]
    intro t ht
    rw [StieltjesFunction.measure_singleton, (hU t ht.1).1, sub_self, ENNReal.ofReal_zero]
  have hsub : U ⊆ O ∪ E := fun t ht => by
    by_cases h : t ∈ O
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  exact measure_mono_null hsub (measure_union_null hOnull hEnull)

end AvramDividend.BailOut.DBE



open Set Filter Topology Function MeasureTheory

namespace AvramDividend.BailOut.DBE

lemma rsup_rc {h : ℝ → ℝ} (hrc : ∀ t, ContinuousWithinAt h (Ici t) t)
    (hb : ∀ t, ∃ c, ∀ u ≤ t, h u ≤ c) (t : ℝ) : ContinuousWithinAt (rsup h) (Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hrc t) (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hts : t ≤ s := hs
  obtain ⟨c, hc⟩ := hb s
  have h1 : rsup h t ≤ rsup h s := rsup_mono_t hc hts
  obtain ⟨c', hc'⟩ := hb t
  have ht : h t ≤ rsup h t := le_rsup hc' le_rfl
  have h2 : rsup h s ≤ rsup h t + ε / 2 := by
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · linarith [le_rsup hc' hut]
    · have := hδb (show u ∈ Ici t from hut.le)
        (by rw [Real.dist_eq] at hst ⊢; rw [abs_lt] at hst ⊢; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this; linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma rsup_eq_countable {h : ℝ → ℝ} (hrc : ∀ t, ContinuousWithinAt h (Ici t) t)
    {t c : ℝ} (hc : ∀ u ≤ t, h u ≤ c) :
    rsup h t = max (h t) (⨆ q : {q : ℚ // (q : ℝ) < t}, h q) := by
  have hne : Nonempty {q : ℚ // (q : ℝ) < t} := by
    obtain ⟨q, hq⟩ := exists_rat_lt t; exact ⟨⟨q, hq⟩⟩
  have hbdd : BddAbove (range fun q : {q : ℚ // (q : ℝ) < t} => h q) :=
    ⟨c, by rintro _ ⟨q, rfl⟩; exact hc _ q.2.le⟩
  apply le_antisymm
  · refine rsup_le fun s hs => ?_
    rcases lt_or_eq_of_le hs with hlt | rfl
    · apply le_max_of_le_right
      by_contra hcon
      push Not at hcon
      set S := ⨆ q : {q : ℚ // (q : ℝ) < t}, h q
      obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hrc s) (h s - S) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < min t (s + δ) by
        exact lt_min hlt (by linarith))
      have hqt : (q : ℝ) < t := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hqs : (q : ℝ) < s + δ := lt_of_lt_of_le hq2 (min_le_right _ _)
      have := hδb (show (q : ℝ) ∈ Ici s from hq1.le)
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this
      have hle : h q ≤ S := le_ciSup hbdd (⟨q, hqt⟩ : {q : ℚ // (q : ℝ) < t})
      linarith
    · exact le_max_left _ _
  · exact max_le (le_rsup hc le_rfl) (ciSup_le fun q => le_rsup hc q.2.le)

lemma rsup_measurable {Ω : Type*} {m : MeasurableSpace Ω} {H : Ω → ℝ → ℝ} {t : ℝ}
    (hrc : ∀ ω, ∀ s, ContinuousWithinAt (H ω) (Ici s) s)
    (hb : ∀ ω, ∃ c, ∀ u ≤ t, H ω u ≤ c)
    (hm : ∀ s ≤ t, Measurable[m] fun ω => H ω s) :
    Measurable[m] fun ω => rsup (H ω) t := by
  have : (fun ω => rsup (H ω) t) =
      fun ω => max (H ω t) (⨆ q : {q : ℚ // (q : ℝ) < t}, H ω q) := by
    funext ω; obtain ⟨c, hc⟩ := hb ω; exact rsup_eq_countable (hrc ω) hc
  rw [this]
  exact (hm t le_rfl).max (Measurable.iSup fun q => hm _ q.2.le)

section Iter

variable {y : ℝ → ℝ} {a : ℝ}

lemma iter_rc (hy : PathHyp y a) (n : ℕ) : ∀ t,
    ContinuousWithinAt (iter y a n).1 (Ici t) t ∧ ContinuousWithinAt (iter y a n).2 (Ici t) t := by
  have hR : ∀ L : ℝ → ℝ, (∀ t, ContinuousWithinAt L (Ici t) t) →
      (∀ t, ∃ c, ∀ u ≤ t, max 0 (L u - y u) ≤ c) →
      ∀ t, ContinuousWithinAt (updR y L) (Ici t) t := fun L hL hb t =>
    rsup_rc (fun s => continuousWithinAt_const.max ((hL s).sub (hy.rc s))) hb t
  have hLu : ∀ R : ℝ → ℝ, (∀ t, ContinuousWithinAt R (Ici t) t) →
      (∀ t, ∃ c, ∀ u ≤ t, max 0 (y u + R u - a) ≤ c) →
      ∀ t, ContinuousWithinAt (updL y a R) (Ici t) t := fun R hR' hb t =>
    rsup_rc (fun s => continuousWithinAt_const.max (((hy.rc s).add (hR' s)).sub
      continuousWithinAt_const)) hb t
  have bR : ∀ m : ℕ, ∀ t, ∃ c, ∀ u ≤ t, max 0 ((iter y a m).1 u - y u) ≤ c := by
    intro m t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := hy.bounds t
    refine ⟨R' t, fun u hu => max_le (hR0 t) ?_⟩
    have h1 := (hb m u hu).1.2; have h2 := (hband u hu).2
    linarith [hR' hu]
  have bL : ∀ m : ℕ, ∀ t, ∃ c, ∀ u ≤ t, max 0 (y u + (iter y a m).2 u - a) ≤ c := by
    intro m t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := hy.bounds t
    refine ⟨L' t, fun u hu => max_le (hL0 t) ?_⟩
    have h1 := (hb m u hu).2.2; have h2 := (hband u hu).1
    linarith [hL' hu]
  induction n with
  | zero =>
    have h0 : ∀ t, ContinuousWithinAt (iter y a 0).1 (Ici t) t := fun t => continuousWithinAt_const
    intro t
    refine ⟨h0 t, ?_⟩
    rw [iter_snd]; exact hR _ h0 (bR 0) t
  | succ n ih =>
    have h1 : ∀ t, ContinuousWithinAt (iter y a (n + 1)).1 (Ici t) t := by
      rw [iter_fst_succ]; exact hLu _ (fun t => (ih t).2) (bL n)
    intro t
    refine ⟨h1 t, ?_⟩
    rw [iter_snd]; exact hR _ h1 (bR (n + 1)) t

end Iter

section Meas

variable {Ω : Type*} {mm : ℝ → MeasurableSpace Ω} {Y : Ω → ℝ → ℝ} {a : ℝ}

lemma iter_measurable (hmm : Monotone mm) (hy : ∀ ω, PathHyp (Y ω) a)
    (hY : ∀ s, Measurable[mm s] fun ω => Y ω s) (n : ℕ) : ∀ t,
    Measurable[mm t] (fun ω => (iter (Y ω) a n).1 t) ∧
      Measurable[mm t] (fun ω => (iter (Y ω) a n).2 t) := by
  have bR : ∀ m : ℕ, ∀ ω t, ∃ c, ∀ u ≤ t, max 0 ((iter (Y ω) a m).1 u - Y ω u) ≤ c := by
    intro m ω t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := (hy ω).bounds t
    refine ⟨R' t, fun u hu => max_le (hR0 t) ?_⟩
    have h1 := (hb m u hu).1.2; have h2 := (hband u hu).2
    linarith [hR' hu]
  have bL : ∀ m : ℕ, ∀ ω t, ∃ c, ∀ u ≤ t, max 0 (Y ω u + (iter (Y ω) a m).2 u - a) ≤ c := by
    intro m ω t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := (hy ω).bounds t
    refine ⟨L' t, fun u hu => max_le (hL0 t) ?_⟩
    have h1 := (hb m u hu).2.2; have h2 := (hband u hu).1
    linarith [hL' hu]
  have stepR : ∀ m : ℕ, (∀ t, Measurable[mm t] fun ω => (iter (Y ω) a m).1 t) →
      ∀ t, Measurable[mm t] fun ω => (iter (Y ω) a m).2 t := by
    intro m hm t
    simp_rw [iter_snd]
    refine rsup_measurable (H := fun ω u => max 0 ((iter (Y ω) a m).1 u - Y ω u))
      (fun ω s => continuousWithinAt_const.max (((iter_rc (hy ω) m s).1).sub ((hy ω).rc s)))
      (fun ω => bR m ω t) (fun s hs => ?_)
    exact measurable_const.max (((hm s).mono (hmm hs) le_rfl).sub ((hY s).mono (hmm hs) le_rfl))
  induction n with
  | zero =>
    have h0 : ∀ t, Measurable[mm t] fun ω => (iter (Y ω) a 0).1 t := fun t => measurable_const
    exact fun t => ⟨h0 t, stepR 0 h0 t⟩
  | succ n ih =>
    have h1 : ∀ t, Measurable[mm t] fun ω => (iter (Y ω) a (n + 1)).1 t := by
      intro t
      simp_rw [iter_fst_succ]
      refine rsup_measurable (H := fun ω u => max 0 (Y ω u + (iter (Y ω) a n).2 u - a))
        (fun ω s => continuousWithinAt_const.max ((((hy ω).rc s).add
          ((iter_rc (hy ω) n s).2)).sub continuousWithinAt_const))
        (fun ω => bL n ω t) (fun s hs => ?_)
      exact measurable_const.max ((((hY s).mono (hmm hs) le_rfl).add
        (((ih s).2).mono (hmm hs) le_rfl)).sub measurable_const)
    exact fun t => ⟨h1 t, stepR (n + 1) h1 t⟩

lemma Lst_measurable (hmm : Monotone mm) (hy : ∀ ω, PathHyp (Y ω) a)
    (hY : ∀ s, Measurable[mm s] fun ω => Y ω s) (t : ℝ) :
    Measurable[mm t] (fun ω => Lst (Y ω) a t) ∧ Measurable[mm t] (fun ω => Rst (Y ω) a t) :=
  ⟨Measurable.iSup fun n => (iter_measurable hmm hy hY n t).1,
    Measurable.iSup fun n => (iter_measurable hmm hy hY n t).2⟩

end Meas

end AvramDividend.BailOut.DBE



open Set Filter Topology Function MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DBE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- the input path `x + X`, extended by `min x a` to negative times -/
noncomputable def ypath (Lv : SpectrallyNegativeLevy P 𝓕) (x a : ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  if t < 0 then min x a else x + Lv.X t.toNNReal ω

lemma ypath_of_nonneg (Lv : SpectrallyNegativeLevy P 𝓕) (x a : ℝ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    ypath Lv x a ω t = x + Lv.X t.toNNReal ω := by
  simp [ypath, not_lt.2 ht]

lemma ypath_hyp (Lv : SpectrallyNegativeLevy P 𝓕) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (ω : Ω) :
    PathHyp (ypath Lv x a ω) a := by
  refine ⟨ha, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t 0 with ht | ht
    · refine (continuousWithinAt_const (b := min x a)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
        simp [ypath, show s < 0 from hs]
      · simp [ypath, ht]
    · have hc : ContinuousWithinAt (fun s : ℝ => x + Lv.X s.toNNReal ω) (Ici t) t :=
        continuousWithinAt_const.add (ContinuousWithinAt.comp (f := fun s : ℝ => s.toNNReal)
          (g := fun u => Lv.X u ω) (Lv.right_continuous ω t.toNNReal)
          continuous_real_toNNReal.continuousWithinAt
          (fun s hs => Real.toNNReal_le_toNNReal hs))
      refine hc.congr (fun s hs => ypath_of_nonneg Lv x a ω (ht.trans hs))
        (ypath_of_nonneg Lv x a ω ht)
  · rcases lt_or_ge 0 t with ht | ht
    · obtain ⟨l, hl⟩ := Lv.left_limits ω t.toNNReal (Real.toNNReal_pos.2 ht)
      refine ⟨x + l, ?_⟩
      have h1 : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[<] t) (𝓝[<] t.toNNReal) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨continuous_real_toNNReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (Real.toNNReal_lt_toNNReal_iff ht).2 hs
      refine (tendsto_const_nhds.add (hl.comp h1)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact (ypath_of_nonneg Lv x a ω hs.1.le).symm
    · refine ⟨min x a, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [ypath, show s < 0 from lt_of_lt_of_le hs ht]
  · simp only [ypath, ht, if_true]
    exact ⟨le_min hx ha.le, min_le_right _ _⟩

lemma ypath_meas (Lv : SpectrallyNegativeLevy P 𝓕) (x a : ℝ) (s : ℝ) :
    Measurable[𝓕 s.toNNReal] fun ω => ypath Lv x a ω s := by
  unfold ypath
  by_cases hs : s < 0
  · simp only [hs, if_true]; exact measurable_const
  · simp only [hs, if_false]; exact measurable_const.add (Lv.adapted s.toNNReal)

open _root_.Classical in
/-- the double-barrier policy: modified on the null set of paths with upward jumps -/
noncomputable def dbPolicy (Lv : SpectrallyNegativeLevy P 𝓕) (x a : ℝ) : Policy Ω where
  L t ω := if ω ∈ BridgeAux.jumpSet Lv then 0 else
    if t = 0 then 0 else Lst (ypath Lv x a ω) a (t : ℝ)
  R t ω := if ω ∈ BridgeAux.jumpSet Lv then 0 else Rst (ypath Lv x a ω) a (t : ℝ)

section Main

variable (Lv : SpectrallyNegativeLevy P 𝓕) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
include hx ha

lemma fp_of (ω : Ω) : FP (ypath Lv x a ω) a (Lst (ypath Lv x a ω) a) (Rst (ypath Lv x a ω) a) :=
  fp_Lst (ypath_hyp Lv hx ha ω)

omit hx ha in
lemma leftLim_zero_of_neg {f : ℝ → ℝ} (hf : ∀ s < 0, f s = 0) {t : ℝ} (ht : t ≤ 0) :
    leftLim f t = 0 := by
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hf s (lt_of_lt_of_le hs ht)).symm

lemma Rst_zero (ω : Ω) : Rst (ypath Lv x a ω) a 0 = 0 := by
  have hy := ypath_hyp Lv hx ha ω
  have h := fp_of Lv hx ha ω
  by_contra hne
  have hG : leftLim (Rst (ypath Lv x a ω) a) 0 < Rst (ypath Lv x a ω) a 0 := by
    rw [leftLim_zero_of_neg (fun s hs => Rst_neg hy hs) le_rfl]
    exact lt_of_le_of_ne (h.G_nonneg 0) (Ne.symm hne)
  have hV0 := h.jumpG hG
  have hF : leftLim (Lst (ypath Lv x a ω) a) 0 < Lst (ypath Lv x a ω) a 0 := by
    rw [leftLim_zero_of_neg (fun s hs => Lst_neg hy hs) le_rfl]
    have h0 : ypath Lv x a ω 0 = x := by
      rw [ypath_of_nonneg Lv x a ω le_rfl]; simp [Lv.X_zero]
    rw [h0] at hV0
    linarith [h.G_nonneg 0, lt_of_le_of_ne (h.G_nonneg 0) (Ne.symm hne)]
  have hVa := h.jumpF hF
  linarith

lemma pathExtL_eq (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) {s : ℝ} (hs : s ≠ 0) :
    pathExt (fun t => (dbPolicy Lv x a).L t ω) s = Lst (ypath Lv x a ω) a s := by
  have hy := ypath_hyp Lv hx ha ω
  unfold pathExt dbPolicy
  simp only [hω, if_false]
  rcases lt_or_gt_of_ne hs with h | h
  · simp [h, Lst_neg hy h]
  · have h1 : s.toNNReal ≠ 0 := by
      intro h2; rw [Real.toNNReal_eq_zero] at h2; linarith
    simp [not_lt.2 h.le, h1, Real.coe_toNNReal _ h.le]

lemma pathExtR_eq (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) :
    pathExt (fun t => (dbPolicy Lv x a).R t ω) = Rst (ypath Lv x a ω) a := by
  have hy := ypath_hyp Lv hx ha ω
  funext s
  unfold pathExt dbPolicy
  simp only [hω, if_false]
  rcases lt_or_ge s 0 with h | h
  · simp [h, Rst_neg hy h]
  · simp [not_lt.2 h, Real.coe_toNNReal _ h]

lemma rightLim_pathExtL (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) (t : ℝ) :
    rightLim (pathExt (fun t => (dbPolicy Lv x a).L t ω)) t = Lst (ypath Lv x a ω) a t := by
  have hy := ypath_hyp Lv hx ha ω
  have h := fp_of Lv hx ha ω
  apply rightLim_eq_of_tendsto
  have hc := (continuousWithinAt_Ioi_iff_Ici.2 (h.rcF ha hy.rc t)).tendsto
  apply hc.congr'
  have hne : ∀ᶠ s in 𝓝[>] t, s ≠ 0 := by
    rcases lt_or_ge t 0 with ht | ht
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
      exact ne_of_lt hs
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ne_of_gt (lt_of_le_of_lt ht hs)
  filter_upwards [hne] with s hs
  exact (pathExtL_eq Lv hx ha ω hω hs).symm

lemma monotone_pathExtL (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) :
    Monotone (pathExt (fun t => (dbPolicy Lv x a).L t ω)) := by
  have h := fp_of Lv hx ha ω
  have hy := ypath_hyp Lv hx ha ω
  intro s s' hss
  by_cases hs : s = 0
  · subst hs
    have h0 : pathExt (fun t => (dbPolicy Lv x a).L t ω) 0 = 0 := by
      unfold pathExt dbPolicy; simp [hω]
    rw [h0]
    by_cases hs' : s' = 0
    · rw [hs', h0]
    · rw [pathExtL_eq Lv hx ha ω hω hs']; exact h.F_nonneg _
  · by_cases hs' : s' = 0
    · subst hs'
      have h0 : pathExt (fun t => (dbPolicy Lv x a).L t ω) 0 = 0 := by
        unfold pathExt dbPolicy; simp [hω]
      rw [h0, pathExtL_eq Lv hx ha ω hω hs]
      have : s < 0 := lt_of_le_of_ne hss hs
      rw [Lst_neg hy this]
    · rw [pathExtL_eq Lv hx ha ω hω hs, pathExtL_eq Lv hx ha ω hω hs']
      exact h.monoF hss

lemma pathMeasureL_eq (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) :
    pathMeasure (fun t => (dbPolicy Lv x a).L t ω) =
      (⟨Lst (ypath Lv x a ω) a, (fp_of Lv hx ha ω).monoF,
        (fp_of Lv hx ha ω).rcF ha (ypath_hyp Lv hx ha ω).rc⟩ : StieltjesFunction ℝ).measure := by
  have hm := monotone_pathExtL Lv hx ha ω hω
  unfold pathMeasure
  rw [dif_pos hm]
  congr 1
  ext t
  rw [Monotone.stieltjesFunction_eq]
  exact rightLim_pathExtL Lv hx ha ω hω t

lemma pathMeasureR_eq (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) :
    pathMeasure (fun t => (dbPolicy Lv x a).R t ω) =
      (⟨Rst (ypath Lv x a ω) a, (fp_of Lv hx ha ω).monoG,
        (fp_of Lv hx ha ω).rcG ha (ypath_hyp Lv hx ha ω).rc⟩ : StieltjesFunction ℝ).measure := by
  have hm : Monotone (pathExt (fun t => (dbPolicy Lv x a).R t ω)) := by
    rw [pathExtR_eq Lv hx ha ω hω]; exact (fp_of Lv hx ha ω).monoG
  unfold pathMeasure
  rw [dif_pos hm]
  congr 1
  ext t
  rw [Monotone.stieltjesFunction_eq, pathExtR_eq Lv hx ha ω hω]
  exact ((fp_of Lv hx ha ω).rightLim_eq ha ((ypath_hyp Lv hx ha ω).rc t)).2

lemma controlledRight_eq (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) {t : ℝ} (ht : 0 ≤ t) :
    controlledRight Lv x (dbPolicy Lv x a) t ω =
      ypath Lv x a ω t - Lst (ypath Lv x a ω) a t + Rst (ypath Lv x a ω) a t := by
  unfold controlledRight
  rw [rightLim_pathExtL Lv hx ha ω hω t, ypath_of_nonneg Lv x a ω ht]
  simp only [dbPolicy, hω, if_false, Real.coe_toNNReal _ ht]

omit hx ha in
lemma controlled_eq (ω : Ω) (hω : ω ∉ BridgeAux.jumpSet Lv) {t : ℝ≥0} (ht : 0 < t) :
    controlled Lv x (dbPolicy Lv x a) t ω =
      ypath Lv x a ω t - Lst (ypath Lv x a ω) a t + Rst (ypath Lv x a ω) a t := by
  unfold controlled
  rw [ypath_of_nonneg Lv x a ω (NNReal.coe_nonneg t)]
  simp only [dbPolicy, hω, if_false, ne_of_gt ht, Real.toNNReal_coe]

theorem dbPolicy_isPolicy [IsProbabilityMeasure P] : IsPolicy 𝓕 (dbPolicy Lv x a) := by
  have hJ0 : MeasurableSet[𝓕 0] (BridgeAux.jumpSet Lv) :=
    Lv.filtration_complete _ (BridgeAux.jumpSet_null Lv)
  have hmm : Monotone fun s : ℝ => 𝓕 s.toNNReal := fun s t hst =>
    𝓕.mono (Real.toNNReal_le_toNNReal hst)
  have hmeas := Lst_measurable hmm (ypath_hyp Lv hx ha) (ypath_meas Lv x a)
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω => ?_, fun ω => ?_, fun ω t => ?_, fun ω t => ?_,
    fun t => ?_, fun t => ?_⟩
  · by_cases hω : ω ∈ BridgeAux.jumpSet Lv
    · simp only [dbPolicy, hω, if_true]; exact monotone_const
    · have h := fp_of Lv hx ha ω
      intro s s' hss
      simp only [dbPolicy, hω, if_false]
      by_cases hs : s = 0
      · simp only [hs, if_true]; split_ifs
        · exact le_rfl
        · exact h.F_nonneg _
      · have hs' : s' ≠ 0 := by
          intro h'; apply hs; exact le_antisymm (h' ▸ hss) bot_le
        simp only [hs, hs', if_false]
        exact h.monoF (by exact_mod_cast hss)
  · by_cases hω : ω ∈ BridgeAux.jumpSet Lv
    · simp only [dbPolicy, hω, if_true]; exact monotone_const
    · have h := fp_of Lv hx ha ω
      intro s s' hss
      simp only [dbPolicy, hω, if_false]
      exact h.monoG (by exact_mod_cast hss)
  · simp [dbPolicy]
  · by_cases hω : ω ∈ BridgeAux.jumpSet Lv
    · simp [dbPolicy, hω]
    · simp only [dbPolicy, hω, if_false, NNReal.coe_zero]; exact Rst_zero Lv hx ha ω
  · by_cases hω : ω ∈ BridgeAux.jumpSet Lv
    · simp only [dbPolicy, hω, if_true]; exact continuousWithinAt_const
    · have h := fp_of Lv hx ha ω
      have hy := ypath_hyp Lv hx ha ω
      by_cases ht : t = 0
      · subst ht
        refine continuousWithinAt_const (b := (0 : ℝ)).congr (fun s hs => ?_) ?_
        · have : s = 0 := le_antisymm hs bot_le
          simp [dbPolicy, hω, this]
        · simp [dbPolicy, hω]
      · have htpos : (0 : ℝ) < t := by
          have : (0 : ℝ≥0) < t := lt_of_le_of_ne bot_le (Ne.symm ht)
          exact_mod_cast this
        -- `Lst` is continuous at `t` (no upward jump)
        have hcont : ContinuousAt (Lst (ypath Lv x a ω) a) t := by
          rw [h.monoF.continuousAt_iff_leftLim_eq_rightLim,
            (h.rightLim_eq ha (hy.rc t)).1]
          obtain ⟨l, hl⟩ := Lv.left_limits ω t (lt_of_le_of_ne bot_le (Ne.symm ht))
          have hj := BridgeAux.noPosJump_of_not_mem Lv ω hω t l
            (lt_of_le_of_ne bot_le (Ne.symm ht)) hl
          have h1 : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have := continuous_real_toNNReal.tendsto (t : ℝ)
              rw [Real.toNNReal_coe] at this
              exact this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with s hs
              have := (Real.toNNReal_lt_toNNReal_iff htpos).2 hs
              rwa [Real.toNNReal_coe] at this
          have hl' : Tendsto (ypath Lv x a ω) (𝓝[<] (t : ℝ)) (𝓝 (x + l)) := by
            refine (tendsto_const_nhds.add (hl.comp h1)).congr' ?_
            filter_upwards [Ioo_mem_nhdsLT htpos] with s hs
            exact (ypath_of_nonneg Lv x a ω hs.1.le).symm
          refine h.leftLimF_eq ha hl' ?_
          rw [ypath_of_nonneg Lv x a ω (NNReal.coe_nonneg t), Real.toNNReal_coe]; linarith
        have hc2 : ContinuousAt (fun s : ℝ≥0 => Lst (ypath Lv x a ω) a (s : ℝ)) t :=
          hcont.comp NNReal.continuous_coe.continuousAt
        refine (hc2.congr ?_).continuousWithinAt
        filter_upwards [isOpen_ne.mem_nhds ht] with s hs
        simp [dbPolicy, hω, hs]
  · by_cases hω : ω ∈ BridgeAux.jumpSet Lv
    · simp only [dbPolicy, hω, if_true]; exact continuousWithinAt_const
    · have h := fp_of Lv hx ha ω
      have hy := ypath_hyp Lv hx ha ω
      simp only [dbPolicy, hω, if_false]
      exact ContinuousWithinAt.comp (f := fun s : ℝ≥0 => (s : ℝ))
        (g := Rst (ypath Lv x a ω) a) (h.rcG ha hy.rc t)
        NNReal.continuous_coe.continuousWithinAt (fun s hs => by exact_mod_cast hs)
  · have hJ : MeasurableSet[𝓕 t] (BridgeAux.jumpSet Lv) := 𝓕.mono bot_le _ hJ0
    have h1 : Measurable[𝓕 t] fun ω => Lst (ypath Lv x a ω) a (t : ℝ) := by
      have := (hmeas (t : ℝ)).1; rwa [Real.toNNReal_coe] at this
    exact Measurable.ite hJ measurable_const (Measurable.ite (MeasurableSet.const _)
      measurable_const h1)
  · have hJ : MeasurableSet[𝓕 t] (BridgeAux.jumpSet Lv) := 𝓕.mono bot_le _ hJ0
    have h1 : Measurable[𝓕 t] fun ω => Rst (ypath Lv x a ω) a (t : ℝ) := by
      have := (hmeas (t : ℝ)).2; rwa [Real.toNNReal_coe] at this
    exact Measurable.ite hJ measurable_const h1

theorem dbPolicy_isDoubleBarrier [IsProbabilityMeasure P] :
    IsDoubleBarrier Lv a x (dbPolicy Lv x a) := by
  refine ⟨dbPolicy_isPolicy Lv hx ha, ?_⟩
  have hae : ∀ᵐ ω ∂P, ω ∉ BridgeAux.jumpSet Lv :=
    measure_eq_zero_iff_ae_notMem.1 (BridgeAux.jumpSet_null Lv)
  filter_upwards [hae] with ω hω
  have h := fp_of Lv hx ha ω
  have hy := ypath_hyp Lv hx ha ω
  set y := ypath Lv x a ω with hydef
  set F := Lst y a
  set G := Rst y a
  have hFn : ∀ s < 0, F s = 0 := fun s hs => Lst_neg hy hs
  have hGn : ∀ s < 0, G s = 0 := fun s hs => Rst_neg hy hs
  have hA : (pathMeasure fun t => (dbPolicy Lv x a).L t ω)
      {t : ℝ | 0 ≤ t ∧ controlledRight Lv x (dbPolicy Lv x a) t ω = a}ᶜ = 0 := by
    rw [pathMeasureL_eq Lv hx ha ω hω]
    apply stieltjes_null
    intro t ht
    simp only [mem_compl_iff, mem_ofPred_eq, not_and] at ht
    show leftLim F t = F t ∧ ∃ δ > 0, ∀ s ∈ Ico t (t + δ), F s = F t
    rcases lt_or_ge t 0 with htn | htn
    · refine ⟨by rw [leftLim_zero_of_neg hFn htn.le, hFn t htn],
        -t, by linarith, fun s hs => ?_⟩
      rw [hFn t htn, hFn s (by linarith [hs.2])]
    · have hV : y t - F t + G t < a := by
        have h1 := ht htn
        rw [controlledRight_eq Lv hx ha ω hω htn] at h1
        exact lt_of_le_of_ne (h.V_le t) h1
      refine ⟨?_, h.constF ha hy.rc hV⟩
      by_contra hne
      have := h.jumpF (lt_of_le_of_ne (h.monoF.leftLim_le le_rfl) hne)
      linarith
  have hB : (pathMeasure fun t => (dbPolicy Lv x a).R t ω)
      {t : ℝ | 0 ≤ t ∧ controlledRight Lv x (dbPolicy Lv x a) t ω = 0}ᶜ = 0 := by
    rw [pathMeasureR_eq Lv hx ha ω hω]
    apply stieltjes_null
    intro t ht
    simp only [mem_compl_iff, mem_ofPred_eq, not_and] at ht
    show leftLim G t = G t ∧ ∃ δ > 0, ∀ s ∈ Ico t (t + δ), G s = G t
    rcases lt_or_ge t 0 with htn | htn
    · refine ⟨by rw [leftLim_zero_of_neg hGn htn.le, hGn t htn],
        -t, by linarith, fun s hs => ?_⟩
      rw [hGn t htn, hGn s (by linarith [hs.2])]
    · have hV : 0 < y t - F t + G t := by
        have h1 := ht htn
        rw [controlledRight_eq Lv hx ha ω hω htn] at h1
        exact lt_of_le_of_ne (h.V_nonneg t) (Ne.symm h1)
      refine ⟨?_, h.constG ha hy.rc hV⟩
      by_contra hne
      have := h.jumpG (lt_of_le_of_ne (h.monoG.leftLim_le le_rfl) hne)
      linarith
  refine ⟨fun t ht => ?_, fun t ht => ?_, hA, hB, ?_⟩
  · rw [controlled_eq Lv ω hω ht]; exact ⟨h.V_nonneg t, h.V_le t⟩
  · rw [controlledRight_eq Lv hx ha ω hω ht]; exact ⟨h.V_nonneg t, h.V_le t⟩
  · refine Measure.MutuallySingular.mk hA hB fun t _ => ?_
    by_contra hc
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hc
    rw [h1] at h2; linarith

end Main

theorem exists_db [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (a : ℝ) (ha : 0 < a)
    (x : ℝ) (hx : 0 ≤ x) : ∃ π : Policy Ω, IsDoubleBarrier Lv a x π :=
  ⟨dbPolicy Lv x a, dbPolicy_isDoubleBarrier Lv hx ha⟩

end AvramDividend.BailOut.DBE


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {𝓕 : MeasureTheory.Filtration NNReal mΩ}
    (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) :
    ∃ π : AvramDividend.BailOut.Policy Ω, AvramDividend.BailOut.IsDoubleBarrier Lv a x π :=
  AvramDividend.BailOut.DBE.exists_db Lv a ha x hx

