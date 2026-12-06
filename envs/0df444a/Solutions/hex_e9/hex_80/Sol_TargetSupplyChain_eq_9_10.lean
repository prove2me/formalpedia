-- Prove2me | solution 1 for TargetSupplyChain.eq_9_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:52:19.603053+00:00
-- url     : https://prove2.me/submissions/1fa20d0f-dc03-445e-b20a-a720b9aeecab

import Mathlib
import Definitions.hex_c8.hex_aa.Def_TargetSupplyChain_Model

open MeasureTheory

namespace TargetSupplyChain

/-- `E[min(D, y)]` for `D ~ U[a, a + b]` as `(1/b) ∫_a^{a+b} min d y`. -/
theorem expSales_eq_intervalIntegral (P : Params) (hb : 0 < P.b) (y : ℝ) :
    expSales P y = (1 / P.b) * ∫ d in P.a..(P.a + P.b), min d y := by
  unfold expSales demandLaw
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

theorem expSales_of_le (P : Params) (hb : 0 < P.b) {y : ℝ} (hy : y ≤ P.a) :
    expSales P y = y := by
  rw [expSales_eq_intervalIntegral P hb]
  have : ∫ d in P.a..(P.a + P.b), min d y = ∫ _ in P.a..(P.a + P.b), y := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le (by linarith)] at hd
    exact min_eq_right (by linarith [hd.1])
  rw [this, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem expSales_of_ge (P : Params) (hb : 0 < P.b) {y : ℝ} (hy : P.a + P.b ≤ y) :
    expSales P y = P.a + P.b / 2 := by
  rw [expSales_eq_intervalIntegral P hb]
  have : ∫ d in P.a..(P.a + P.b), min d y = ∫ d in P.a..(P.a + P.b), d := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le (by linarith)] at hd
    exact min_eq_left (by linarith [hd.2])
  rw [this, integral_id]
  field_simp
  ring

theorem expSales_of_mem (P : Params) (hb : 0 < P.b) {y : ℝ} (hy : y ∈ Set.Icc P.a (P.a + P.b)) :
    expSales P y = y - (y - P.a) ^ 2 / (2 * P.b) := by
  rw [expSales_eq_intervalIntegral P hb]
  have hc : Continuous fun d : ℝ => min d y := continuous_id.min continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ d in P.a..y, min d y = ∫ d in P.a..y, d := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le hy.1] at hd
    exact min_eq_left hd.2
  have h2 : ∫ d in y..(P.a + P.b), min d y = ∫ _ in y..(P.a + P.b), y := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le hy.2] at hd
    exact min_eq_right hd.1
  rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem central_aux (P : Params) (hP : P.Standing) :
    IsGreatest (centralProfit P '' Set.Ici 0)
        ((P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (2 * P.b * P.p) - P.p * P.a ^ 2 / (2 * P.b)) ∧
      ∀ y : ℝ, 0 ≤ y →
        (centralProfit P y =
            (P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (2 * P.b * P.p) - P.p * P.a ^ 2 / (2 * P.b) ↔
          y = (P.p * (P.a + P.b) - P.b * P.c) / P.p) := by
  obtain ⟨hc, hcp, ha, hb⟩ := hP
  have hp : 0 < P.p := by linarith
  set V := (P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (2 * P.b * P.p) - P.p * P.a ^ 2 / (2 * P.b)
    with hV
  set ys := (P.p * (P.a + P.b) - P.b * P.c) / P.p with hys
  have hys' : ys = P.a + P.b * (P.p - P.c) / P.p := by rw [hys]; field_simp; ring
  have hfrac : 0 < P.b * (P.p - P.c) / P.p := by apply div_pos; nlinarith; exact hp
  have hfrac' : P.b * (P.p - P.c) / P.p < P.b := by
    rw [div_lt_iff₀ hp]; nlinarith
  have hV' : V = (P.p - P.c) * P.a + P.b * (P.p - P.c) ^ 2 / (2 * P.p) := by
    rw [hV]; field_simp; ring
  have hgap : 0 < P.b * (P.p - P.c) ^ 2 / (2 * P.p) := by
    have : 0 < P.p - P.c := by linarith
    positivity
  -- on [a, a+b] the profit is V minus a square
  have hmid : ∀ y ∈ Set.Icc P.a (P.a + P.b),
      centralProfit P y = V - P.p / (2 * P.b) * (y - ys) ^ 2 := by
    intro y hy
    rw [centralProfit, expSales_of_mem P hb hy, hV', hys']
    field_simp
    ring
  have hlow : ∀ y, y < P.a → centralProfit P y < V := by
    intro y hy
    rw [centralProfit, expSales_of_le P hb hy.le, hV']
    nlinarith
  have hymem : ys ∈ Set.Icc P.a (P.a + P.b) := by
    rw [hys']; constructor <;> linarith
  have hhigh : ∀ y, P.a + P.b < y → centralProfit P y < V := by
    intro y hy
    have h1 := hmid (P.a + P.b) ⟨by linarith, le_refl _⟩
    have h2 : centralProfit P y = centralProfit P (P.a + P.b) - P.c * (y - (P.a + P.b)) := by
      rw [centralProfit, centralProfit, expSales_of_ge P hb hy.le,
        expSales_of_ge P hb (le_refl _)]
      ring
    have : 0 ≤ P.p / (2 * P.b) * (P.a + P.b - ys) ^ 2 := by positivity
    nlinarith
  have hle : ∀ y, centralProfit P y ≤ V := by
    intro y
    rcases lt_or_ge y P.a with h | h
    · exact (hlow y h).le
    rcases le_or_gt y (P.a + P.b) with h' | h'
    · rw [hmid y ⟨h, h'⟩]
      have : 0 ≤ P.p / (2 * P.b) * (y - ys) ^ 2 := by positivity
      linarith
    · exact (hhigh y h').le
  refine ⟨⟨⟨ys, by simp only [Set.mem_Ici]; linarith [hymem.1], ?_⟩, ?_⟩, ?_⟩
  · rw [hmid ys hymem]; simp
  · rintro _ ⟨y, _, rfl⟩
    exact hle y
  · intro y _
    constructor
    · intro hy
      rcases lt_or_ge y P.a with h | h
      · exact absurd hy (hlow y h).ne
      rcases le_or_gt y (P.a + P.b) with h' | h'
      · rw [hmid y ⟨h, h'⟩] at hy
        have hq : P.p / (2 * P.b) * (y - ys) ^ 2 = 0 := by linarith
        have : P.p / (2 * P.b) ≠ 0 := by positivity
        have := (mul_eq_zero.mp hq).resolve_left this
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        linarith
      · exact absurd hy (hhigh y h').ne
    · rintro rfl
      rw [hmid ys hymem]; simp

theorem expProfit_eq (P : Params) (hb : 0 < P.b) (w y : ℝ) :
    expProfit P w y = P.p * expSales P y - w * y := by
  have hc : Continuous fun d : ℝ => min d y := continuous_id.min continuous_const
  have h : expProfit P w y = (1 / P.b) * ∫ d in P.a..(P.a + P.b), (P.p * min d y - w * y) := by
    unfold expProfit demandLaw
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  rw [h, expSales_eq_intervalIntegral P hb, intervalIntegral.integral_sub
    ((hc.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- The risk-neutral best response for `w ∈ [c, p)` is `r(w) = (p(a + b) − b w)/p`. -/
theorem br_iff (P : Params) (hP : P.Standing) {w : ℝ} (hw : w ∈ Set.Ico P.c P.p) (y : ℝ) :
    IsRNBestResponse P w y ↔ y = (P.p * (P.a + P.b) - P.b * w) / P.p := by
  obtain ⟨hc, hcp, ha, hb⟩ := hP
  set P' : Params := ⟨P.p, w, P.a, P.b⟩
  have hP' : P'.Standing := ⟨by simp [P']; linarith [hw.1], hw.2, ha, hb⟩
  have hE : ∀ y, expProfit P w y = centralProfit P' y := by
    intro y; rw [expProfit_eq P hb]; rfl
  obtain ⟨⟨⟨y0, hy0, hfy0⟩, hub⟩, hchar⟩ := central_aux P' hP'
  have hle : ∀ y, 0 ≤ y → centralProfit P' y ≤ _ := fun y hy => hub ⟨y, hy, rfl⟩
  constructor
  · rintro ⟨hy, hmax⟩
    refine (hchar y hy).mp (le_antisymm (hle y hy) ?_)
    rw [← hfy0, ← hE, ← hE]; exact hmax y0 hy0
  · intro hy
    have hy0' := (hchar y0 hy0).mp hfy0
    have : y = y0 := by rw [hy, hy0']
    subst this
    refine ⟨hy0, fun y' hy' => ?_⟩
    rw [hE, hE, hfy0]; exact hle y' hy'

end TargetSupplyChain

open TargetSupplyChain Filter Topology in
theorem solution (P : Params) (hP : P.Standing) :
    (P.a < P.b * P.xi →
      (∀ w y : ℝ, nnOutcome P w y ↔
          w = (P.p * (P.a + P.b) + P.b * P.c) / (2 * P.b) ∧
            y = (P.p * (P.a + P.b) - P.b * P.c) / (2 * P.p)) ∧
        supplierProfit P ((P.p * (P.a + P.b) + P.b * P.c) / (2 * P.b))
            ((P.p * (P.a + P.b) - P.b * P.c) / (2 * P.p)) =
          (P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (4 * P.b * P.p) ∧
        retailerProfit P ((P.p * (P.a + P.b) + P.b * P.c) / (2 * P.b))
            ((P.p * (P.a + P.b) - P.b * P.c) / (2 * P.p)) =
          (P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (8 * P.b * P.p) - P.p * P.a ^ 2 / (2 * P.b)) ∧
    (P.b * P.xi ≤ P.a →
      (∀ w y : ℝ, nnOutcome P w y ↔ w = P.p ∧ y = P.a) ∧
        retailerProfit P P.p P.a = 0 ∧
        supplierProfit P P.p P.a = (P.p - P.c) * P.a) := by
  have hP0 := hP
  obtain ⟨hc, hcp, ha, hb⟩ := hP
  have hp : 0 < P.p := by linarith
  set r : ℝ → ℝ := fun w => (P.p * (P.a + P.b) - P.b * w) / P.p with hr
  set g : ℝ → ℝ := fun w => (w - P.c) * r w with hg
  have hrc : Continuous r := by rw [hr]; fun_prop
  have hgc : Continuous g := by rw [hg]; fun_prop
  -- generic characterization of outcomes
  have key : ∀ w0 v : ℝ,
      IsLUB {π : ℝ | ∃ w' y' : ℝ, w' ∈ Set.Ico P.c P.p ∧ IsRNBestResponse P w' y' ∧
        π = (w' - P.c) * y'} v →
      (∃ ws : ℕ → ℝ, (∀ n, ws n ∈ Set.Ico P.c P.p) ∧ Tendsto ws atTop (𝓝 w0) ∧
        Tendsto (fun n => g (ws n)) atTop (𝓝 v)) →
      (∀ w ∈ Set.Ico P.c P.p, (w - w0) ^ 2 ≤ P.p / P.b * (v - g w)) →
      ∀ w y : ℝ, nnOutcome P w y ↔ w = w0 ∧ y = r w0 := by
    intro w0 v hlub hseq hsq w y
    constructor
    · rintro ⟨v', hlub', ws, ys, hmem, hv, hw, hy⟩
      have hvv : v' = v := hlub'.unique hlub
      subst hvv
      have hys : ∀ n, ys n = r (ws n) := fun n => (br_iff P hP0 (hmem n).1 _).mp (hmem n).2
      have hgs : Tendsto (fun n => g (ws n)) atTop (𝓝 v') := by
        simpa [hg, hys] using hv
      -- (ws n - w0)^2 → 0
      have hsq0 : Tendsto (fun n => (ws n - w0) ^ 2) atTop (𝓝 0) := by
        have hup : Tendsto (fun n => P.p / P.b * (v' - g (ws n))) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := v')).sub hgs
          simpa using this.const_mul (P.p / P.b)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun n => sq_nonneg _) (fun n => hsq _ (hmem n).1)
      have hws : Tendsto ws atTop (𝓝 w0) := by
        have h1 : Tendsto (fun n => |ws n - w0|) atTop (𝓝 0) := by
          have := hsq0.sqrt
          simpa [Real.sqrt_sq_eq_abs] using this
        have h2 := (tendsto_zero_iff_abs_tendsto_zero _).mpr h1
        simpa using h2.add_const w0
      have hw' : w = w0 := tendsto_nhds_unique hw hws
      refine ⟨hw', ?_⟩
      have hyr : Tendsto ys atTop (𝓝 (r w0)) := by
        have := (hrc.tendsto w0).comp hws
        simpa [Function.comp_def, ← hys] using this
      exact tendsto_nhds_unique hy hyr
    · rintro ⟨rfl, rfl⟩
      obtain ⟨ws, hmem, hws, hgs⟩ := hseq
      refine ⟨v, hlub, ws, fun n => r (ws n), fun n => ⟨hmem n, (br_iff P hP0 (hmem n) _).mpr rfl⟩,
        hgs, hws, (hrc.tendsto w).comp hws⟩
  have hS : ∀ π, π ∈ {π : ℝ | ∃ w' y' : ℝ, w' ∈ Set.Ico P.c P.p ∧ IsRNBestResponse P w' y' ∧
        π = (w' - P.c) * y'} ↔ ∃ w' ∈ Set.Ico P.c P.p, π = g w' := by
    intro π
    constructor
    · rintro ⟨w', y', hw', hbr, rfl⟩
      exact ⟨w', hw', by rw [(br_iff P hP0 hw' y').mp hbr]⟩
    · rintro ⟨w', hw', rfl⟩
      exact ⟨w', r w', hw', (br_iff P hP0 hw' _).mpr rfl, rfl⟩
  have hxi : P.b * P.xi = P.b * (P.p - P.c) / P.p := by rw [Params.xi]; ring
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · rw [hxi, lt_div_iff₀ hp] at h1
    set ws := (P.p * (P.a + P.b) + P.b * P.c) / (2 * P.b) with hws
    have hwsmem : ws ∈ Set.Ico P.c P.p := by
      rw [hws]; constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hid : ∀ w, g ws - g w = P.b / P.p * (w - ws) ^ 2 := by
      intro w; simp only [hg, hr, hws]; field_simp; ring
    have hry : r ws = (P.p * (P.a + P.b) - P.b * P.c) / (2 * P.p) := by
      simp only [hr, hws]; field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · have := key ws (g ws) ?_ ⟨fun _ => ws, fun _ => hwsmem, tendsto_const_nhds,
        tendsto_const_nhds⟩ ?_
      · intro w y; rw [this w y, hry]
      · refine IsGreatest.isLUB ⟨(hS _).mpr ⟨ws, hwsmem, rfl⟩, ?_⟩
        intro π hπ
        obtain ⟨w', _, rfl⟩ := (hS π).mp hπ
        have := hid w'
        have : 0 ≤ P.b / P.p * (w' - ws) ^ 2 := by positivity
        linarith
      · intro w _
        rw [hid w]; field_simp; rfl
    · rw [supplierProfit, hws]; field_simp; ring
    · have hmem : (P.p * (P.a + P.b) - P.b * P.c) / (2 * P.p) ∈ Set.Icc P.a (P.a + P.b) := by
        constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith
        · rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [retailerProfit, expSales_of_mem P hb hmem, hws]
      field_simp
      ring
  · rw [hxi, div_le_iff₀ hp] at h2
    have hrp : r P.p = P.a := by simp only [hr]; field_simp; ring
    have hineq : ∀ w, w ≤ P.p → P.b / P.p * (w - P.p) ^ 2 ≤ g P.p - g w := by
      intro w hw
      have e : g P.p - g w = ((P.p - w) * (P.p * P.a - P.b * (P.p - P.c)) + P.b * (P.p - w) ^ 2)
          / P.p := by
        simp only [hg, hr]; field_simp; ring
      rw [e, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
      have : 0 ≤ (P.p - w) * (P.p * P.a - P.b * (P.p - P.c)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · set ws : ℕ → ℝ := fun n => P.p - (P.p - P.c) * (1 / ((n : ℝ) + 1)) with hwsd
      have hwsmem : ∀ n, ws n ∈ Set.Ico P.c P.p := by
        intro n
        have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        simp only [hwsd]
        constructor <;> nlinarith
      have hwst : Tendsto ws atTop (𝓝 P.p) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (P.p - P.c)).const_sub P.p
        simpa [hwsd] using this
      have := key P.p (g P.p) ?_ ⟨ws, hwsmem, hwst, (hgc.tendsto _).comp hwst⟩ ?_
      · intro w y; rw [this w y, hrp]
      · refine ⟨?_, ?_⟩
        · intro π hπ
          obtain ⟨w', hw', rfl⟩ := (hS π).mp hπ
          have := hineq w' hw'.2.le
          have : 0 ≤ P.b / P.p * (w' - P.p) ^ 2 := by positivity
          linarith
        · intro u hu
          have hlim := (hgc.tendsto _).comp hwst
          refine le_of_tendsto' hlim (fun n => hu ((hS _).mpr ⟨ws n, hwsmem n, rfl⟩))
      · intro w hw
        have := hineq w hw.2.le
        rw [div_mul_eq_mul_div, div_le_iff₀ hp] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        linarith
    · rw [retailerProfit, expSales_of_le P hb le_rfl]; ring
    · rfl
