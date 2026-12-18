-- Prove2me | solution 1 for SelDisclosure.claim_6
-- status  : ACCEPTED   (disprove)
-- author  : @amenyxia
-- created : 2026-12-18T08:42:17.74718+00:00
-- url     : https://prove2.me/submissions/88ff17ff-8e87-4bf2-b007-431b66e8cc0f

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq

open MeasureTheory ProbabilityTheory Filter Topology
open SelDisclosure

section Counterexample6

private noncomputable def pSeq (l : ℕ) (x : ℝ) : ℝ := (x * (1 - x)) ^ (2 * l + 1)

private lemma pSeq_nonneg {l : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ pSeq l x :=
  pow_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) _

private lemma pSeq_nonpos_of_notMem {l : ℕ} {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) : pSeq l x ≤ 0 := by
  unfold pSeq
  have hneg : x * (1 - x) ≤ 0 := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h <;> nlinarith
  have hpow : (x * (1 - x)) ^ (2 * l + 1) = (x * (1 - x)) ^ (2 * l) * (x * (1 - x)) := pow_succ _ _
  rw [hpow]
  have heven : 0 ≤ (x * (1 - x)) ^ (2 * l) := by
    rw [mul_comm 2 l, pow_mul]; exact sq_nonneg _
  exact mul_nonpos_of_nonneg_of_nonpos heven hneg

private lemma pSeq_symm (l : ℕ) (x : ℝ) : pSeq l (1 - x) = pSeq l x := by
  unfold pSeq; congr 1; ring

private lemma pSeq_cont (l : ℕ) : Continuous (pSeq l) := by unfold pSeq; fun_prop

private noncomputable def normConst (l : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, pSeq l x

private lemma normConst_pos (l : ℕ) : 0 < normConst l := by
  unfold normConst
  refine intervalIntegral.integral_pos zero_lt_one (pSeq_cont l).continuousOn ?_ ?_
  · intro x hx; exact pSeq_nonneg ⟨hx.1.le, hx.2⟩
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    unfold pSeq
    positivity

private noncomputable def gSeq (l : ℕ) (x : ℝ) : ℝ := max 0 (pSeq l x / normConst l)

private lemma gSeq_nonneg (l : ℕ) (x : ℝ) : 0 ≤ gSeq l x := le_max_left _ _

private lemma gSeq_support (l : ℕ) (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) : gSeq l x = 0 := by
  unfold gSeq
  apply max_eq_left
  exact div_nonpos_of_nonpos_of_nonneg (pSeq_nonpos_of_notMem hx) (normConst_pos l).le

private lemma gSeq_of_mem (l : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gSeq l x = pSeq l x / normConst l := by
  unfold gSeq
  apply max_eq_right
  exact div_nonneg (pSeq_nonneg hx) (normConst_pos l).le

private lemma gSeq_eq_indicator (l : ℕ) :
    gSeq l = Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => pSeq l x / normConst l) := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, gSeq_of_mem l x hx]
  · rw [Set.indicator_of_notMem hx, gSeq_support l x hx]

private lemma gSeq_cont (l : ℕ) : Continuous (gSeq l) :=
  continuous_const.max ((pSeq_cont l).div_const _)

private lemma gSeq_integrable (l : ℕ) : Integrable (gSeq l) := by
  rw [gSeq_eq_indicator]
  exact (((pSeq_cont l).div_const _).integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma gSeq_total (l : ℕ) : ∫ x, gSeq l x = 1 := by
  rw [gSeq_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div]
  change normConst l / normConst l = 1
  exact div_self (normConst_pos l).ne'

private lemma pSeq_div_contDiff (l : ℕ) : ContDiff ℝ ⊤ (fun x => pSeq l x / normConst l) := by
  unfold pSeq; fun_prop

private lemma leftDerivIter_gSeq (l n : ℕ) :
    ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      leftDerivIter (gSeq l) n y = iteratedDeriv n (fun x => pSeq l x / normConst l) y := by
  induction n with
  | zero =>
    intro y hy
    simp only [leftDerivIter, iteratedDeriv_zero]
    exact gSeq_of_mem l y (Set.Ioc_subset_Icc_self hy)
  | succ n ih =>
    intro y hy
    simp only [leftDerivIter]
    have hev : leftDerivIter (gSeq l) n =ᶠ[nhdsWithin y (Set.Iic y)]
        iteratedDeriv n (fun x => pSeq l x / normConst l) := by
      have : Set.Ioc 0 y ∈ nhdsWithin y (Set.Iic y) := Ioc_mem_nhdsLE hy.1
      filter_upwards [this] with z hz
      exact ih z ⟨hz.1, hz.2.trans hy.2⟩
    rw [hev.derivWithin_eq (ih y hy)]
    have hd : DifferentiableAt ℝ (iteratedDeriv n (fun x => pSeq l x / normConst l)) y :=
      ((pSeq_div_contDiff l).differentiable_iteratedDeriv n (by simp)) y
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic y), iteratedDeriv_succ]

private lemma gSeq_mainText (l n : ℕ) : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter (gSeq l) n) (Set.Iic x) x := by
  intro x hx
  have hev : leftDerivIter (gSeq l) n =ᶠ[nhdsWithin x (Set.Iic x)]
      iteratedDeriv n (fun z => pSeq l z / normConst l) := by
    have : Set.Ioc 0 x ∈ nhdsWithin x (Set.Iic x) := Ioc_mem_nhdsLE hx.1
    filter_upwards [this] with z hz
    exact leftDerivIter_gSeq l n z ⟨hz.1, hz.2.trans hx.2⟩
  have hd : DifferentiableAt ℝ (iteratedDeriv n (fun z => pSeq l z / normConst l)) x :=
    ((pSeq_div_contDiff l).differentiable_iteratedDeriv n (by simp)) x
  exact hd.differentiableWithinAt.congr_of_eventuallyEq hev (leftDerivIter_gSeq l n x hx)

private lemma gSeq_mean (l : ℕ) : ∫ μ, μ * gSeq l μ = 1 / 2 := by
  have hfn : (fun μ => μ * gSeq l μ) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun μ => μ * (pSeq l μ / normConst l)) := by
    funext μ
    by_cases hμ : μ ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hμ, gSeq_of_mem l μ hμ]
    · rw [Set.indicator_of_notMem hμ, gSeq_support l μ hμ, mul_zero]
  rw [hfn, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∫ μ in (0 : ℝ)..1, μ * (pSeq l μ / normConst l) =
      (∫ μ in (0 : ℝ)..1, μ * pSeq l μ) / normConst l := by
    simp_rw [← mul_div_assoc]
    exact intervalIntegral.integral_div _ _
  rw [hsub]
  have hsym : ∫ μ in (0 : ℝ)..1, μ * pSeq l μ = ∫ μ in (0 : ℝ)..1, (1 - μ) * pSeq l μ := by
    have hc := intervalIntegral.integral_comp_sub_left (f := fun μ => μ * pSeq l μ) (a := (0 : ℝ)) (b := (1 : ℝ)) (1 : ℝ)
    simp only [sub_zero, sub_self, pSeq_symm] at hc
    exact hc.symm
  have hsplit : ∫ μ in (0 : ℝ)..1, (1 - μ) * pSeq l μ =
      (∫ μ in (0 : ℝ)..1, pSeq l μ) - ∫ μ in (0 : ℝ)..1, μ * pSeq l μ := by
    have hfun : (fun μ => (1 - μ) * pSeq l μ) = fun μ => pSeq l μ - μ * pSeq l μ := by funext μ; ring
    rw [hfun, intervalIntegral.integral_sub]
    · exact (pSeq_cont l).intervalIntegrable _ _
    · exact (continuous_id.mul (pSeq_cont l)).intervalIntegrable _ _
  have hhalf : ∫ μ in (0 : ℝ)..1, μ * pSeq l μ = normConst l / 2 := by
    change ∫ μ in (0 : ℝ)..1, μ * pSeq l μ = (∫ μ in (0 : ℝ)..1, pSeq l μ) / 2
    linarith
  rw [hhalf, div_div, mul_comm (2 : ℝ), ← div_div, div_self (normConst_pos l).ne']

private lemma gSeq_var_tendsto :
    Tendsto (fun l => ∫ μ, (μ - 1 / 2) ^ 2 * gSeq l μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 4) (Real.sqrt (ε / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (half_pos hε))
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_sq : δ ^ 2 ≤ ε / 2 := by
    have h1 : δ ≤ Real.sqrt (ε / 2) := min_le_right _ _
    calc δ ^ 2 ≤ (Real.sqrt (ε / 2)) ^ 2 := sq_le_sq' (by linarith) h1
      _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
  let c : ℝ := (1 / 4 - δ ^ 2) / (1 / 4 - (δ / 2) ^ 2)
  have hden_pos : 0 < 1 / 4 - (δ / 2) ^ 2 := by nlinarith
  have hnum_pos : 0 < 1 / 4 - δ ^ 2 := by nlinarith
  have hc_nonneg : 0 ≤ c := div_nonneg hnum_pos.le hden_pos.le
  have hc_lt1 : c < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith
  have ht_pow : Tendsto (fun l : ℕ => (1 / δ) * c ^ (2 * l + 1)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun l : ℕ => c ^ (2 * l + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt1).comp
        (Filter.tendsto_atTop_mono (fun l : ℕ => show l ≤ 2 * l + 1 from by omega) tendsto_id)
    simpa using ht1.const_mul (1 / δ)
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp ht_pow) (ε / 2) (half_pos hε)
  refine ⟨L, fun l hl => ?_⟩
  have hbound_norm : δ * (1 / 4 - (δ / 2) ^ 2) ^ (2 * l + 1) ≤ normConst l := by
    let a := 1 / 2 - δ / 2
    let b := 1 / 2 + δ / 2
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hb1 : b ≤ 1 := by dsimp [b]; linarith
    have hsplit1 : ∫ x in (0 : ℝ)..1, pSeq l x =
        (∫ x in (0 : ℝ)..a, pSeq l x) + (∫ x in a..b, pSeq l x) + ∫ x in b..1, pSeq l x := by
      have hint : IntervalIntegrable (pSeq l) volume 0 1 := (pSeq_cont l).intervalIntegrable _ _
      have h0a_sub : Set.uIcc (0 : ℝ) a ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le ha0, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (hab.trans hb1)
      have hab_sub : Set.uIcc a b ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc ha0 hb1
      have h0b_sub : Set.uIcc (0 : ℝ) b ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le (ha0.trans hab), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right hb1
      have hb1_sub : Set.uIcc b 1 ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le hb1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left (ha0.trans hab)
      have h12 : (∫ x in (0 : ℝ)..a, pSeq l x) + (∫ x in a..b, pSeq l x) = ∫ x in (0 : ℝ)..b, pSeq l x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set h0a_sub) (hint.mono_set hab_sub)
      rw [h12]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set h0b_sub) (hint.mono_set hb1_sub)).symm
    have hi1 : 0 ≤ ∫ x in (0 : ℝ)..a, pSeq l x :=
      intervalIntegral.integral_nonneg ha0 fun x hx => pSeq_nonneg ⟨hx.1, hx.2.trans (by linarith)⟩
    have hi3 : 0 ≤ ∫ x in b..1, pSeq l x :=
      intervalIntegral.integral_nonneg hb1 fun x hx => pSeq_nonneg ⟨(ha0.trans hab).trans hx.1, hx.2⟩
    have hi2 : δ * (1 / 4 - (δ / 2) ^ 2) ^ (2 * l + 1) ≤ ∫ x in a..b, pSeq l x := by
      have hconst : ∫ _ in a..b, (1 / 4 - (δ / 2) ^ 2) ^ (2 * l + 1) =
          δ * (1 / 4 - (δ / 2) ^ 2) ^ (2 * l + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : b - a = δ := by dsimp [a, b]; ring
        rw [this]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((pSeq_cont l).intervalIntegrable _ _) fun x hx => ?_
      have hbase : 1 / 4 - (δ / 2) ^ 2 ≤ x * (1 - x) := by
        have hx1 : - (δ / 2) ≤ x - 1 / 2 := by
          have : 1 / 2 - δ / 2 ≤ x := hx.1
          linarith
        have hx2 : x - 1 / 2 ≤ δ / 2 := by
          have : x ≤ 1 / 2 + δ / 2 := hx.2
          linarith
        have hsq : (x - 1 / 2) ^ 2 ≤ (δ / 2) ^ 2 := abs_le.mp (abs_le.mpr ⟨hx1, hx2⟩) |> fun _ =>
          sq_le_sq' hx1 hx2
        have hid : x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2 := by ring
        linarith
      exact pow_le_pow_left₀ hden_pos.le hbase _
    unfold normConst
    linarith
  have houter : ∀ x, δ ≤ |x - 1 / 2| → gSeq l x ≤ (1 / δ) * c ^ (2 * l + 1) := by
    intro x hx
    by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
    · rw [gSeq_of_mem l x hxI, div_le_iff₀ (normConst_pos l)]
      have hnum : pSeq l x ≤ (1 / 4 - δ ^ 2) ^ (2 * l + 1) := by
        have hxsq : δ ^ 2 ≤ (x - 1 / 2) ^ 2 := by
          rw [← sq_abs (x - 1 / 2)]
          exact sq_le_sq' (by linarith) hx
        have hid : x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2 := by ring
        have hle_b : x * (1 - x) ≤ 1 / 4 - δ ^ 2 := by linarith
        exact pow_le_pow_left₀ (mul_nonneg hxI.1 (sub_nonneg.mpr hxI.2)) hle_b _
      have hpow_c : (1 / 4 - δ ^ 2) ^ (2 * l + 1) =
          c ^ (2 * l + 1) * (1 / 4 - (δ / 2) ^ 2) ^ (2 * l + 1) := by
        rw [← mul_pow, show c * (1 / 4 - (δ / 2) ^ 2) = 1 / 4 - δ ^ 2 from div_mul_cancel₀ _ hden_pos.ne']
      calc pSeq l x ≤ (1 / 4 - δ ^ 2) ^ (2 * l + 1) := hnum
        _ = (1 / δ) * c ^ (2 * l + 1) * (δ * (1 / 4 - (δ / 2) ^ 2) ^ (2 * l + 1)) := by
            rw [hpow_c]; field_simp [hδ_pos.ne']
        _ ≤ (1 / δ) * c ^ (2 * l + 1) * normConst l := by
            refine mul_le_mul_of_nonneg_left hbound_norm ?_
            exact mul_nonneg (one_div_nonneg.mpr hδ_pos.le) (pow_nonneg hc_nonneg _)
    · rw [gSeq_support l x hxI]
      exact mul_nonneg (one_div_nonneg.mpr hδ_pos.le) (pow_nonneg hc_nonneg _)
  have hpoint : ∀ x, (x - 1 / 2) ^ 2 * gSeq l x ≤
      δ ^ 2 * gSeq l x + (1 / δ) * c ^ (2 * l + 1) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) x := by
    intro x
    by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hxI, mul_one]
      by_cases hdx : |x - 1 / 2| < δ
      · have hsq : (x - 1 / 2) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs (x - 1 / 2)]
          exact sq_le_sq' (by linarith [abs_nonneg (x - 1 / 2)]) hdx.le
        have h1 : (x - 1 / 2) ^ 2 * gSeq l x ≤ δ ^ 2 * gSeq l x :=
          mul_le_mul_of_nonneg_right hsq (gSeq_nonneg l x)
        have h2 : 0 ≤ (1 / δ) * c ^ (2 * l + 1) :=
          mul_nonneg (one_div_nonneg.mpr hδ_pos.le) (pow_nonneg hc_nonneg _)
        linarith
      · have hle_x : (x - 1 / 2) ^ 2 ≤ 1 := by nlinarith [hxI.1, hxI.2]
        have h1 : (x - 1 / 2) ^ 2 * gSeq l x ≤ 1 * gSeq l x :=
          mul_le_mul_of_nonneg_right hle_x (gSeq_nonneg l x)
        have h2 : gSeq l x ≤ (1 / δ) * c ^ (2 * l + 1) := houter x (le_of_not_gt hdx)
        have h3 : 0 ≤ δ ^ 2 * gSeq l x := mul_nonneg (sq_nonneg δ) (gSeq_nonneg l x)
        linarith
    · rw [gSeq_support l x hxI, Set.indicator_of_notMem hxI, mul_zero, mul_zero, mul_zero, add_zero]
  have hint_lhs : Integrable (fun x => (x - 1 / 2) ^ 2 * gSeq l x) := by
    have hfn : (fun x => (x - 1 / 2) ^ 2 * gSeq l x) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => (x - 1 / 2) ^ 2 * gSeq l x) := by
      funext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, gSeq_support l x hx, mul_zero]
    rw [hfn]
    exact (((by fun_prop : Continuous fun x : ℝ => (x - 1 / 2) ^ 2).mul
      (gSeq_cont l)).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hint_ind : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => (1 : ℝ))) :=
    ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hint_rhs : Integrable (fun x => δ ^ 2 * gSeq l x +
      (1 / δ) * c ^ (2 * l + 1) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) x) :=
    ((gSeq_integrable l).const_mul _).add (hint_ind.const_mul _)
  have hint_mono := integral_mono hint_lhs hint_rhs hpoint
  have hrhs_val : ∫ x, δ ^ 2 * gSeq l x +
      (1 / δ) * c ^ (2 * l + 1) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) x =
      δ ^ 2 + (1 / δ) * c ^ (2 * l + 1) := by
    rw [integral_add ((gSeq_integrable l).const_mul _) (hint_ind.const_mul _),
      integral_const_mul, gSeq_total, mul_one, integral_const_mul,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one, mul_one]
  rw [hrhs_val] at hint_mono
  have hl_dist := hL l hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hδ_pos.le) (pow_nonneg hc_nonneg _))] at hl_dist
  have hvar_nonneg : 0 ≤ ∫ μ, (μ - 1 / 2) ^ 2 * gSeq l μ :=
    integral_nonneg fun μ => mul_nonneg (sq_nonneg _) (gSeq_nonneg l μ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hvar_nonneg]
  linarith

private noncomputable def Gs6 (l : ℕ) : Game 2 (Fin 2) where
  θ := ![0, 1]
  θ_mono := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  prior := ![1, 0]
  prior_nonneg := by intro j; fin_cases j <;> simp
  prior_sum := by simp
  f := fun j d => if d = j then 1 else 0
  f_nonneg := by intro j d; split_ifs <;> norm_num
  f_sum := by intro j; simp
  g := fun _ => gSeq l
  g_nonneg := fun _ x => gSeq_nonneg l x
  g_support := fun _ x hx => gSeq_support l x hx
  g_integrable := fun _ => gSeq_integrable l
  g_total := fun _ => gSeq_total l

private lemma Gs6_mainText (l : ℕ) : MainTextData (Gs6 l) :=
  ⟨gSeq l, fun _ => rfl, (gSeq_cont l).continuousOn, by simp [gSeq, pSeq], gSeq_mainText l⟩

private noncomputable def e0 : Fin 2 → ℝ := ![1, 0]

private lemma e0_belief : IsBeliefVec e0 :=
  ⟨fun j => by fin_cases j <;> norm_num [e0], by simp [e0]⟩

private lemma measurable_dataset_Gs6 (l : ℕ) : Measurable (dataset (Gs6 l)) := by
  refine measurable_pi_lambda _ fun d => ?_
  exact measurable_fst.mul ((measurable_of_countable (fun j : Fin 2 => (Gs6 l).f j d)).comp measurable_snd)

private lemma canSend_self_Gs6 (l : ℕ) (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    CanSend (dataset (Gs6 l) t) (dataset (Gs6 l) t) :=
  ⟨fun d => mul_nonneg ht.1 ((Gs6 l).f_nonneg t.2 d), le_rfl⟩

private lemma outcomeAt_eq_of_Gs6 (l : ℕ) (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    outcomeAt (Gs6 l) (fun _ => e0) (dataset (Gs6 l) t) = 0 := by
  have hpm0 : ∀ m : Fin 2 → ℝ, postMean (Gs6 l) (fun _ => e0) m = 0 := fun m => by
    simp [postMean, Gs6, e0, Fin.sum_univ_two]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, dataset (Gs6 l) t, canSend_self_Gs6 l t ht, rfl⟩
    · rintro _ ⟨m', _, rfl⟩; simp [hpm0]
  · apply le_csSup
    · refine ⟨0, ?_⟩; rintro _ ⟨m', _, rfl⟩; simp [hpm0]
    · exact ⟨dataset (Gs6 l) t, canSend_self_Gs6 l t ht, hpm0 _⟩

private lemma imitEq_Gs6 (l : ℕ) :
    IsImitationEq (Gs6 l) (Kernel.deterministic (dataset (Gs6 l)) (measurable_dataset_Gs6 l)) (fun _ => e0) := by
  let σ := Kernel.deterministic (dataset (Gs6 l)) (measurable_dataset_Gs6 l)
  let β : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ => e0
  have hmk : IsMarkovKernel σ := by unfold σ; infer_instance
  have hmeas_ds := measurable_dataset_Gs6 l
  have hmeas_pair : Measurable (fun t : ℝ × Fin 2 => (t, dataset (Gs6 l) t)) := measurable_id.prodMk hmeas_ds
  have htl : typeLaw (Gs6 l) =
      (volume.withDensity (fun μ => ENNReal.ofReal (gSeq l μ))).map (fun μ : ℝ => (μ, (0 : Fin 2))) := by
    simp [typeLaw, Gs6, Fin.sum_univ_two]
  have htl_fin : IsFiniteMeasure (typeLaw (Gs6 l)) := by
    rw [htl]
    have : IsFiniteMeasure (volume.withDensity (fun μ => ENNReal.ofReal (gSeq l μ))) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (gSeq_integrable l) (ae_of_all _ (gSeq_nonneg l)),
        gSeq_total l, ENNReal.ofReal_one]
      exact ENNReal.one_lt_top
    infer_instance
  have hjl : jointLaw (Gs6 l) σ = (typeLaw (Gs6 l)).map (fun t => (t, dataset (Gs6 l) t)) := by
    ext S hS
    rw [jointLaw, Measure.compProd_apply hS, Measure.map_apply hmeas_pair hS]
    have hcongr : (fun a => σ a (Prod.mk a ⁻¹' S)) =
        fun a => Set.indicator ((fun t => (t, dataset (Gs6 l) t)) ⁻¹' S) (fun _ => 1) a := by
      ext a
      have hm : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
      dsimp only [σ]
      rw [Kernel.deterministic_apply, Measure.dirac_apply' (dataset (Gs6 l) a) hm]
      classical
      rw [Set.indicator_apply]
      by_cases h : (a, dataset (Gs6 l) a) ∈ S <;> simp [h]
    rw [hcongr, lintegral_indicator (hS.preimage hmeas_pair)]; simp
  have hml : msgLaw (Gs6 l) σ = (typeLaw (Gs6 l)).map (dataset (Gs6 l)) := by
    rw [msgLaw, hjl, Measure.map_map measurable_snd hmeas_pair]; rfl
  have hpm0 : ∀ m : Fin 2 → ℝ, postMean (Gs6 l) β m = 0 := fun m => by
    simp [postMean, Gs6, β, e0, Fin.sum_univ_two]
  refine ⟨⟨hmk, fun _ => e0_belief, ⟨fun _ => measurable_const, ?_⟩, ?_⟩, ?_⟩
  · intro j A hA
    have hset_meas : MeasurableSet {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
      ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter (hA.preimage measurable_snd)
    have hofReal : Measurable fun m => ENNReal.ofReal (β m j) := ENNReal.measurable_ofReal.comp measurable_const
    have hm0 : Measurable (fun μ : ℝ => (μ, (0 : Fin 2))) := measurable_id.prodMk measurable_const
    have hpre_meas : MeasurableSet ((fun t : ℝ × Fin 2 => (t, dataset (Gs6 l) t)) ⁻¹'
        {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A}) := hset_meas.preimage hmeas_pair
    have hcomp_meas : Measurable fun x => ENNReal.ofReal (β (dataset (Gs6 l) x) j) :=
      hofReal.comp hmeas_ds
    rw [hjl, Measure.map_apply hmeas_pair hset_meas, hml, setLIntegral_map hA hofReal hmeas_ds,
      htl, Measure.map_apply hm0 hpre_meas,
      setLIntegral_map (hA.preimage hmeas_ds) hcomp_meas hm0]
    rcases j with ⟨_ | _ | n, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl; rw [hj0]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset (Gs6 l) t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 0 ∧ p.2 ∈ A}) =
          (fun μ : ℝ => dataset (Gs6 l) (μ, 0)) ⁻¹' A := by ext μ; simp
      rw [hpre_eq]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (β (dataset (Gs6 l) (x, 0)) 0)) (fun _ => 1)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset (Gs6 l) ⁻¹' A)) := by intro μ _; simp [β, e0]
      rw [setLIntegral_congr_fun ((hA.preimage hmeas_ds).preimage hm0) hset]; simp; rfl
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl; rw [hj1]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset (Gs6 l) t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 1 ∧ p.2 ∈ A}) = ∅ := by ext μ; simp
      rw [hpre_eq, measure_empty]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (β (dataset (Gs6 l) (x, 0)) 1)) (fun _ => 0)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset (Gs6 l) ⁻¹' A)) := by intro μ _; simp [β, e0]
      rw [setLIntegral_congr_fun ((hA.preimage hmeas_ds).preimage hm0) hset]; simp
    · omega
  · intro t ht
    have hnotin : dataset (Gs6 l) t ∉ {m | ¬ (CanSend (dataset (Gs6 l) t) m ∧
        ∀ m', CanSend (dataset (Gs6 l) t) m' → postMean (Gs6 l) β m' ≤ postMean (Gs6 l) β m)} := by
      simp only [Set.mem_ofPred_eq, not_not]; exact ⟨canSend_self_Gs6 l t ht, fun m' _ => by simp [hpm0]⟩
    refine measure_mono_null (t := {dataset (Gs6 l) t}ᶜ) (fun m hm hmeq => hnotin ?_) ?_
    · rw [Set.mem_singleton_iff] at hmeq; rwa [hmeq] at hm
    · rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  · intro t ht
    refine ⟨?_, ?_, fun _ => Kernel.deterministic_apply hmeas_ds t⟩
    · have hnotin : dataset (Gs6 l) t ∉ (completeDatasets (Gs6 l))ᶜ := by
        simp only [Set.mem_compl_iff, not_not, completeDatasets, Set.mem_ofPred_eq]; exact ⟨t.1, ht, t.2, rfl⟩
      refine measure_mono_null (t := {dataset (Gs6 l) t}ᶜ) (fun m hm hmeq => hnotin ?_) ?_
      · rw [Set.mem_singleton_iff] at hmeq; rwa [hmeq] at hm
      · rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
    · intro hlt; exfalso
      have h0 : outcomeAt (Gs6 l) β (dataset (Gs6 l) t) = 0 := outcomeAt_eq_of_Gs6 l t ht
      rw [h0] at hlt
      rcases t with ⟨μ, ⟨_ | _ | n, hj⟩⟩
      · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl; rw [hj0] at hlt; norm_num [Gs6] at hlt
      · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl; rw [hj1] at hlt; norm_num [Gs6] at hlt
      · omega

end Counterexample6

theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (Gs : ℕ → Game J D)
    (hGs : ∀ l, MainTextData (Gs l))
    (hθ : ∀ l, (Gs l).θ = (Gs 0).θ) (hp : ∀ l, (Gs l).prior = (Gs 0).prior)
    (hf : ∀ l, (Gs l).f = (Gs 0).f) (hdist : ∀ j k : Fin J, (Gs 0).θ j ≠ (Gs 0).θ k → (Gs 0).f j ≠ (Gs 0).f k)
    (μbar : ℝ) (hmean : ∀ l j, ∫ μ, μ * (Gs l).g j μ = μbar)
    (hvar : ∀ j, Tendsto (fun l => ∫ μ, (μ - μbar) ^ 2 * (Gs l).g j μ) atTop (𝓝 0))
    (σs : ℕ → Kernel (ℝ × Fin J) (D → ℝ)) (βs : ℕ → (D → ℝ) → Fin J → ℝ)
    (hσ : ∀ l, IsImitationEq (Gs l) (σs l) (βs l)),
    ∀ k : Fin J, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun l => (volume.withDensity (fun μ => ENNReal.ofReal ((Gs l).g k μ)))
        {μ | δ < |uhat (Gs l) (βs l) k μ - (Gs 0).θ k|}) atTop (𝓝 0)) := by
  intro H
  have hdist : ∀ j k : Fin 2, (Gs6 0).θ j ≠ (Gs6 0).θ k → (Gs6 0).f j ≠ (Gs6 0).f k := by
    intro j k _ hfeq
    have h1 := congrFun hfeq j
    simp only [Gs6, ↓reduceIte] at h1
    by_cases hjk : j = k
    · exact ‹(Gs6 0).θ j ≠ (Gs6 0).θ k› (by rw [hjk])
    · simp [hjk] at h1
  have ht := H Gs6 Gs6_mainText (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdist
    (1 / 2) (fun l _ => gSeq_mean l) (fun _ => gSeq_var_tendsto)
    (fun l => Kernel.deterministic (dataset (Gs6 l)) (measurable_dataset_Gs6 l))
    (fun _ _ => e0) imitEq_Gs6 1 (1 / 2) (by norm_num)
  have hconst : ∀ l : ℕ, (volume.withDensity (fun μ => ENNReal.ofReal ((Gs6 l).g 1 μ)))
      {μ | (1 / 2 : ℝ) < |uhat (Gs6 l) (fun _ => e0) 1 μ - (Gs6 0).θ 1|} = 1 := by
    intro l
    have hset : {μ : ℝ | (1 / 2 : ℝ) < |uhat (Gs6 l) (fun _ => e0) 1 μ - (Gs6 0).θ 1|} = Set.univ := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hu : uhat (Gs6 l) (fun _ => e0) 1 μ = 0 := by
        unfold uhat outcomeAt
        have hpm0 : ∀ m : Fin 2 → ℝ, postMean (Gs6 l) (fun _ => e0) m = 0 := fun m => by
          simp [postMean, Gs6, e0, Fin.sum_univ_two]
        by_cases hμ0 : 0 ≤ μ
        · have hcs : CanSend (dataset (Gs6 l) (μ, 1)) (0 : Fin 2 → ℝ) :=
            ⟨fun _ => le_rfl, fun d => by dsimp [dataset, Gs6]; split_ifs <;> linarith⟩
          apply le_antisymm
          · apply csSup_le
            · exact ⟨_, (0 : Fin 2 → ℝ), hcs, rfl⟩
            · rintro _ ⟨m', _, rfl⟩; simp [hpm0]
          · rw [← hpm0 0]
            apply le_csSup ⟨0, by rintro _ ⟨m', _, rfl⟩; simp [hpm0]⟩
            exact ⟨0, hcs, rfl⟩
        · have hempty : postMean (Gs6 l) (fun _ => e0) '' {m | CanSend (dataset (Gs6 l) (μ, 1)) m} = ∅ := by
            ext y
            simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro m' hm' _
            have h1 : 0 ≤ m' 1 := hm'.1 1
            have h2 : m' 1 ≤ dataset (Gs6 l) (μ, 1) 1 := hm'.2 1
            dsimp [dataset, Gs6] at h2
            norm_num at h2
            linarith
          rw [hempty, Real.sSup_empty]
      rw [hu]
      simp [Gs6]
      norm_num
    rw [hset, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    dsimp only [Gs6]
    rw [← ofReal_integral_eq_lintegral_ofReal (gSeq_integrable l) (ae_of_all _ (gSeq_nonneg l)),
      gSeq_total l, ENNReal.ofReal_one]
  simp_rw [hconst] at ht
  exact one_ne_zero (tendsto_const_nhds_iff.mp ht)
