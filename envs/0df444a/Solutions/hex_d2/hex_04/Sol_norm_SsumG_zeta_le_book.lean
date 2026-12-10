-- Prove2me | solution 1 for norm_SsumG_zeta_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T00:30:52.686964+00:00
-- url     : https://prove2.me/submissions/8d2ee982-c9b6-41f9-9c9d-7ead7df694e5

import Mathlib
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book
import Theorems.hex_f0.hex_41.Thm_fline_vi_pair_book
import Theorems.hex_9c.hex_7a.Thm_Helfgott_polyDatum_zeta2_book
import Definitions.hex_49.hex_a9.Def_Helfgott_SsumAPI

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real Topology ArithmeticFunction.vonMangoldt
open Helfgott

abbrev C1 := zetaFacts_rect_gtail_book
abbrev C2 := fline_vi_pair_book

namespace Helfgott

noncomputable def Jl (T0 : ℝ) : ℕ := ⌊T0 / 3.48⌋₊ + 1

noncomputable def ZLg (B : ℝ → ℝ) (T0 : ℝ) : ℝ :=
  Real.log (B (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)

/-- Tail windows (radius `3`). -/
noncomputable def Z3g (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B T0 / 0.355) / Real.log (10 / 3)

/-- The growth rate of the tail window count, for a datum with `κ` zeros per `4.4` of height. -/
noncomputable def c3g (κ T0 : ℝ) : ℝ := κ * 4.4 / T0 / Real.log (10 / 3)

/-- `E₁` for Plancherel bounds `Q₁ ≥ ∫|F|²`, `Q₂ ≥ ∫|F'|²`. -/
noncomputable def E1g (B : ℝ → ℝ) (T0 Q1 Q2 : ℝ) : ℝ :=
  ZLg B T0 * ((1 / 3.48) * √(Q1 * (2 * (Jl T0 * 3.48))) + √(Q2 * (2 * (Jl T0 * 3.48))))

/-- `E₂` for a geometric tail `E_B ρ_B^k + E_A ρ_A^k`. -/
noncomputable def E2g (B : ℝ → ℝ) (κ T0 EB' EA' ρB ρA : ℝ) : ℝ :=
  EB' * (2 * Z3g B T0 / (1 - ρB) + 2 * c3g κ T0 / (1 - ρB) ^ 2) +
    EA' * (2 * Z3g B T0 / (1 - ρA) + 2 * c3g κ T0 / (1 - ρA) ^ 2)

end Helfgott

namespace Helfgott.IZ

-- ===== divB_eq_of_mem =====

theorem divB_eq_of_mem {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' u : ℂ} {R R' : ℝ}
    (hu : u ∈ Metric.closedBall c R) (hu' : u ∈ Metric.closedBall c' R') :
    divB f c R u = divB f c' R' u := by
  rw [divB, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hu,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c' R')) hu']

-- ===== db_fact =====

theorem db_fact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' u : ℂ} {R R' : ℝ}
    (hu : u ∈ Metric.closedBall c R) (hu' : u ∈ Metric.closedBall c' R') :
    divB f c R u = divB f c' R' u := by
  rw [divB, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hu,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c' R')) hu']

-- ===== sdb_fact =====

theorem sdb_fact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' : ℂ} {R r' : ℝ}
    (S : Finset ℂ) (hS : ∀ u ∈ S, u ∈ Metric.closedBall c R ∧ u ∈ Metric.closedBall c' |r'|) :
    ((∑ u ∈ S, (divB f c R u).toNat : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c' |r'|) u : ℤ) : ℝ) := by
  set D := MeromorphicOn.divisor f (Metric.closedBall c' |r'|)
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall c' |r'|) := fun z _ => hf.analyticAt z
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c' |r'|)
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  push_cast
  have e : ∀ u ∈ S, ((divB f c R u).toNat : ℝ) = (D u : ℝ) := by
    intro u hu
    rw [divB_eq_of_mem hf (hS u hu).1 (hS u hu).2]
    exact_mod_cast Int.toNat_of_nonneg (hDnn u)
  rw [Finset.sum_congr rfl e]
  have h1 : ∑ u ∈ S, (D u : ℝ) = ∑ u ∈ S.filter (fun u => D u ≠ 0), (D u : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ => by split_ifs with h <;> simp_all
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => by exact_mod_cast hDnn u
  rw [Finset.mem_filter] at hu
  rw [Set.Finite.mem_toFinset, Function.mem_support]; exact hu.2

-- ===== zc_fact =====

theorem zc_fact {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) (T : ℝ)
    {r : ℝ} (hr : 0 < r) (hr10 : r < 10) :
    ((∑ᶠ u, MeromorphicOn.divisor f (closedBall (2 + T * I) |r|) u : ℤ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log (10 / r) := by
  have hc := hp.center_ge T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := hp.B_ge T
  have hf : AnalyticOnNhd ℂ f (closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ => hp.diff.analyticAt z
  have h := hf.sum_divisor_le (r := r) (R := 10) (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; exact hr10) (by linarith) hc0
    (fun w hw => hp.bound T w (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hBc : ‖f (2 + T * I)‖ ≤ B T := hp.bound T _ (mem_closedBall_self (by norm_num))
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))

-- ===== smr_fact =====

theorem smr_fact {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T : ℝ}
    (S : Finset ℂ) (hS : S ⊆ zerosRectD f T)
    (c : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) (hball : ∀ u ∈ S, ‖u - (2 + c * I)‖ ≤ r) :
    ∑ u ∈ S, (multRectD f T u : ℝ) ≤ Real.log (B c / 0.355) / Real.log (10 / r) := by
  have h1 := sdb_fact hp.diff (c := 2) (R := RT T) (c' := 2 + c * I) (r' := r) S
    fun u hu => by
      have hu' := hS hu
      rw [zerosRectD, Finset.mem_filter] at hu'
      have hz := hu'.1
      simp only [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hz
      have hu2 : ‖u - 2‖ < RT T / 2 := hz.2
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have : 0 ≤ RT T / 2 := le_trans (norm_nonneg _) hu2.le
        linarith
      · rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; exact hball u hu
  have h2 := zc_fact hp c hr hr10
  unfold multRectD divB
  push_cast at h1 ⊢
  linarith

-- ===== clw_fact =====

theorem norm_le_of_re_im {z : ℂ} {a b r : ℝ} (hr : 0 ≤ r) (ha : |z.re| ≤ a) (hb : |z.im| ≤ b)
    (habr : a ^ 2 + b ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : z.re ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h4 : z.im ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg z) hr (by norm_num : (2:ℕ) ≠ 0)).1 (by nlinarith)

theorem mem_line_window {u : ℂ} {h T0 : ℝ} (hh : 0 < h) {J : ℕ} (hJ : T0 < J * h) (hu : |u.im| ≤ T0) :
    ((((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) - J) * h ≤ u.im ∧
      u.im ≤ ((((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) - J + 1) * h := by
  have hb := abs_le.1 hu
  have hl : -(J : ℝ) < u.im / h := by rw [lt_div_iff₀ hh]; linarith
  have hfl1 : -(J : ℤ) ≤ ⌊u.im / h⌋ := by rw [Int.le_floor]; push_cast; linarith
  have hnn : 0 ≤ ⌊u.im / h⌋ + J := by linarith
  have hk : (((⌊u.im / h⌋ + J).toNat : ℕ) : ℤ) = ⌊u.im / h⌋ + J := Int.toNat_of_nonneg hnn
  have hkR : (((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) = (⌊u.im / h⌋ : ℝ) + J := by exact_mod_cast hk
  rw [hkR]
  constructor
  · have := Int.floor_le (u.im / h)
    have : (⌊u.im / h⌋ : ℝ) * h ≤ u.im := by rwa [le_div_iff₀ hh] at this
    nlinarith
  · have := Int.lt_floor_add_one (u.im / h)
    have : u.im < ((⌊u.im / h⌋ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at this
    nlinarith

theorem lt_Jl {T0 : ℝ} (_h : 0 ≤ T0) : T0 < Jl T0 * 3.48 := by
  unfold Jl; push_cast
  have := Nat.lt_floor_add_one (T0 / 3.48)
  rw [div_lt_iff₀ (by norm_num)] at this; linarith

theorem log_ratio_pos {r : ℝ} (hr : 0 < r) (hr10 : r < 10) : 0 < Real.log (10 / r) :=
  Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)

theorem iz_log_pos {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) (T : ℝ) :
    0 < Real.log (B T / 0.355) := by
  apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [hp.B_ge T]

theorem iz_log_mono {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T T' : ℝ}
    (h : |T| ≤ |T'|) : Real.log (B T / 0.355) ≤ Real.log (B T' / 0.355) :=
  Real.log_le_log (div_pos (by linarith [hp.B_ge T]) (by norm_num))
    (div_le_div_of_nonneg_right (hp.B_mono T T' h) (by norm_num))

theorem clw_fact {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T T0 : ℝ}
    (hT0 : 0 ≤ T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, u.re = 1 / 2) (him : ∀ u ∈ S, |u.im| ≤ T0) (k : ℕ) :
    ∑ u ∈ S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k), (multRectD f T u : ℝ) ≤
      ZLg B T0 := by
  set F := S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k) with hF
  rcases F.eq_empty_or_nonempty with hE | ⟨u0, hu0⟩
  · rw [hE, Finset.sum_empty]
    exact div_nonneg ((iz_log_pos hp) _).le (log_ratio_pos (by norm_num) (by norm_num)).le
  set c := ((k : ℝ) - Jl T0 + 1 / 2) * 3.48 with hc
  have hJ := lt_Jl hT0
  have hwin : ∀ u ∈ F, |u.im - c| ≤ 1.74 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have hw := mem_line_window (h := 3.48) (by norm_num) hJ (him u huS)
    rw [hk] at hw
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hball : ∀ u ∈ F, ‖u - (2 + c * I)‖ ≤ 2.3 := by
    intro u hu
    have hr := hre u (Finset.mem_filter.1 hu).1
    refine norm_le_of_re_im (a := 1.5) (b := 1.74) (by norm_num) ?_ ?_ (by norm_num)
    · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
      rw [hr]; norm_num
    · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
      simpa using hwin u hu
  have h1 := smr_fact hp F ((Finset.filter_subset _ _).trans hS) c (r := 2.3)
    (by norm_num) (by norm_num) hball
  have hcT : |c| ≤ |T0 + 3.48| := by
    have h0 := hwin u0 hu0
    have h0' := him u0 (Finset.mem_filter.1 hu0).1
    rw [abs_of_pos (by linarith : (0:ℝ) < T0 + 3.48)]
    have := abs_sub_abs_le_abs_sub c u0.im
    rw [abs_sub_comm] at this
    linarith
  refine h1.trans ?_
  unfold ZLg
  exact div_le_div_of_nonneg_right ((iz_log_mono hp) hcT) (log_ratio_pos (by norm_num) (by norm_num)).le

-- ===== ctw_fact =====

theorem ctw_fact {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T T0 : ℝ}
    (hT0 : 0 < T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1) (him : ∀ u ∈ S, T0 < |u.im|)
    (k : ℕ) :
    ∑ u ∈ S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k), (multRectD f T u : ℝ) ≤
      2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) := by
  set F := S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k) with hF
  set c := T0 + ((k : ℝ) + 1 / 2) * 4.4 with hc
  have hL3 := log_ratio_pos (r := 3) (by norm_num) (by norm_num)
  have hpos : ∀ u ∈ F, (k : ℝ) * 4.4 ≤ |u.im| - T0 ∧ |u.im| - T0 < ((k : ℝ) + 1) * 4.4 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have h0 : 0 ≤ (|u.im| - T0) / 4.4 := div_nonneg (by linarith [him u huS]) (by norm_num)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((|u.im| - T0) / 4.4)
    rw [hk] at h1 h2
    constructor
    · rwa [le_div_iff₀ (by norm_num)] at h1
    · rwa [div_lt_iff₀ (by norm_num)] at h2
  have hcount : ∀ (F' : Finset ℂ), F' ⊆ F → ∀ c' : ℝ, |c'| = c →
      (∀ u ∈ F', ‖u - (2 + c' * I)‖ ≤ 3) →
        ∑ u ∈ F', (multRectD f T u : ℝ) ≤ Z3g B T0 + c3g κ T0 * (k + 1) := by
    intro F' hF' c' hc' hball
    have h1 := smr_fact hp F' ((hF'.trans (Finset.filter_subset _ _)).trans hS) c'
      (r := 3) (by norm_num) (by norm_num) hball
    have h2 : Real.log (B c' / 0.355) ≤ Real.log (B T0 / 0.355) + κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 := by
      have e : Real.log (B c' / 0.355) ≤ Real.log (B (T0 + ((k : ℝ) + 1 / 2) * 4.4) / 0.355) := by
        apply (iz_log_mono hp)
        rw [hc', hc, abs_of_pos (by positivity : (0:ℝ) < T0 + ((k : ℝ) + 1 / 2) * 4.4)]
      exact e.trans (hp.growth T0 _ hT0 (by positivity))
    have h3 : κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 ≤ κ * 4.4 / T0 * (k + 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT0]
      have := hp.κ_nonneg
      nlinarith
    refine h1.trans ?_
    unfold Z3g c3g
    rw [div_add' _ _ _ hL3.ne', div_le_div_iff_of_pos_right hL3]
    rw [show κ * 4.4 / T0 / Real.log (10 / 3) * ((k : ℝ) + 1) * Real.log (10 / 3) =
      κ * 4.4 / T0 * (k + 1) by field_simp]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not F (fun u => 0 < u.im)]
  have hp' := hcount (F.filter fun u => 0 < u.im) (Finset.filter_subset _ _) c
    (abs_of_pos (by positivity)) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      rw [abs_of_pos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  have hn := hcount (F.filter fun u => ¬ 0 < u.im) (Finset.filter_subset _ _) (-c)
    (by rw [abs_neg, abs_of_pos (by positivity)]) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      push Not at him0
      rw [abs_of_nonpos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  linarith

-- ===== sbv_fact =====

theorem sbv_fact {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {a b γ : ℝ} (hab : a < b) (hγ : γ ∈ Icc a b) :
    ‖f γ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ t in a..b, ‖f' t‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set M := ∫ t in a..b, ‖f' t‖ with hM
  have hmono : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → ∫ u in c..d, ‖f' u‖ ≤ M := fun c d hc hcd hd =>
    intervalIntegral.integral_mono_interval hc hcd hd
      (Eventually.of_forall fun u => norm_nonneg _) (hf'.norm.intervalIntegrable _ _)
  have hpt : ∀ t ∈ Icc a b, ‖f γ‖ ≤ ‖f t‖ + M := by
    intro t ht
    have hftc : ∫ u in t..γ, f' u = f γ - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u) (hf'.intervalIntegrable _ _)
    have h1 : ‖∫ u in t..γ, f' u‖ ≤ M := by
      rcases le_total t γ with h | h
      · exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono t γ ht.1 h hγ.2)
      · rw [intervalIntegral.integral_symm, norm_neg]
        exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono γ t hγ.1 h ht.2)
    rw [hftc] at h1
    calc ‖f γ‖ = ‖f t + (f γ - f t)‖ := by ring_nf
      _ ≤ ‖f t‖ + ‖f γ - f t‖ := norm_add_le _ _
      _ ≤ ‖f t‖ + M := by linarith
  have hint : ∫ _ in a..b, ‖f γ‖ ≤ ∫ t in a..b, (‖f t‖ + M) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hfc.norm.add continuous_const).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hfc.norm.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint
  have hba : 0 < b - a := by linarith
  rw [one_div, ← div_eq_inv_mul, div_add' _ _ _ hba.ne', le_div_iff₀ hba]
  nlinarith

-- ===== sw_fact =====

theorem sw_fact {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ} (hh : 0 < h)
    (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (_hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∑ u ∈ S, m u * ‖f u.im‖ ≤
      Z * ((1 / h) * (∫ t in (-(J * h))..(J * h), ‖f t‖) + ∫ t in (-(J * h))..(J * h), ‖f' t‖) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set idx : ℂ → ℕ := fun u => (⌊u.im / h⌋ + J).toNat with hidx
  set a : ℕ → ℝ := fun k => ((k : ℝ) - J) * h with ha
  set W : ℕ → ℝ := fun k => (1 / h) * (∫ t in a k..a (k + 1), ‖f t‖) + ∫ t in a k..a (k + 1), ‖f' t‖
    with hW
  have hW0 : ∀ k, 0 ≤ W k := by
    intro k
    have hak : a k ≤ a (k + 1) := by simp only [ha]; push_cast; nlinarith
    have i1 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f t)
    have i2 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f' t)
    simp only [hW]; positivity
  -- each zero lies in its window
  have hwin : ∀ u ∈ S, idx u < 2 * J ∧ u.im ∈ Icc (a (idx u)) (a (idx u + 1)) := by
    intro u hu
    have hb := abs_le.1 (hS u hu)
    have hT0h : T0 / h < J := by rw [div_lt_iff₀ hh]; exact hJ
    have hl : -(J : ℝ) < u.im / h := by
      rw [lt_div_iff₀ hh]; linarith
    have hr : u.im / h < J := lt_of_le_of_lt (div_le_div_of_nonneg_right hb.2 hh.le) hT0h
    have hfl1 : -(J : ℤ) ≤ ⌊u.im / h⌋ := by
      rw [Int.le_floor]; push_cast; linarith
    have hfl2 : ⌊u.im / h⌋ < J := by
      rw [Int.floor_lt]; push_cast; exact hr
    have hnn : 0 ≤ ⌊u.im / h⌋ + J := by linarith
    have hk : ((idx u : ℕ) : ℤ) = ⌊u.im / h⌋ + J := Int.toNat_of_nonneg hnn
    have hkR : ((idx u : ℕ) : ℝ) = (⌊u.im / h⌋ : ℝ) + J := by exact_mod_cast hk
    refine ⟨by omega, ?_, ?_⟩
    · simp only [ha]; rw [hkR]
      have := Int.floor_le (u.im / h)
      have : (⌊u.im / h⌋ : ℝ) * h ≤ u.im := by rwa [le_div_iff₀ hh] at this
      nlinarith
    · simp only [ha]; push_cast; rw [hkR]
      have := Int.lt_floor_add_one (u.im / h)
      have : u.im < ((⌊u.im / h⌋ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at this
      nlinarith
  have hpt : ∀ u ∈ S, ‖f u.im‖ ≤ W (idx u) := by
    intro u hu
    have h1 := sbv_fact hf hf' (a := a (idx u)) (b := a (idx u + 1))
      (by simp only [ha]; push_cast; nlinarith) (hwin u hu).2
    have e : a (idx u + 1) - a (idx u) = h := by simp only [ha]; push_cast; ring
    rw [e] at h1
    exact h1
  calc ∑ u ∈ S, m u * ‖f u.im‖ ≤ ∑ u ∈ S, m u * W (idx u) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (hm u hu)
    _ = ∑ k ∈ Finset.range (2 * J), ∑ u ∈ S.filter (fun u => idx u = k), m u * W (idx u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_range.2 (hwin u hu).1) _).symm
    _ = ∑ k ∈ Finset.range (2 * J), W k * ∑ u ∈ S.filter (fun u => idx u = k), m u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.1 hu).2]; ring
    _ ≤ ∑ k ∈ Finset.range (2 * J), W k * Z :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZ k) (hW0 k)
    _ = Z * ∑ k ∈ Finset.range (2 * J), W k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        congr 1
        simp only [hW]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hfc.norm.intervalIntegrable _ _),
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf'.norm.intervalIntegrable _ _)]
        simp only [ha]; push_cast
        congr 3 <;> ring

-- ===== iv_fact =====

theorem iv_fact {g : ℝ → ℂ} (hg : Continuous g)
    (hg2 : Integrable fun t => ‖g t‖ ^ 2) {A : ℝ} (hA : 0 < A) (hgA : ∫ t, ‖g t‖ ^ 2 ≤ A)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, ‖g t‖ ≤ √(A * (b - a)) := by
  set L := b - a with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set s := √(A * L) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = A * L := Real.sq_sqrt (by positivity)
  set c := s / L with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ t, ‖g t‖ ≤ ‖g t‖ ^ 2 / (2 * c) + c / 2 := by
    intro t
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g t‖ - c)]
  have hgc := hg
  have i1 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c)) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2).intervalIntegrable _ _
  have h1 : ∫ t in a..b, ‖g t‖ ≤ ∫ t in a..b, (‖g t‖ ^ 2 / (2 * c) + c / 2) :=
    intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _) i2 fun t _ => hpt t
  have h2 : ∫ t in a..b, ‖g t‖ ^ 2 ≤ A := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact (setIntegral_le_integral hg2 (Eventually.of_forall fun t => by positivity)).trans hgA
  rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const,
    smul_eq_mul] at h1
  have h3 : (∫ t in a..b, ‖g t‖ ^ 2) / (2 * c) ≤ A / (2 * c) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : A / (2 * c) + (b - a) * (c / 2) = s := by
    rw [← hL, hc]; field_simp; nlinarith [hs2]
  linarith

-- ===== geom_fact =====

theorem geom_fact {S : Finset ℂ} (m : ℂ → ℝ) (_hm : ∀ u ∈ S, 0 ≤ m u) (idx : ℂ → ℕ)
    {Z0 c E ρ : ℝ} (hZ0 : 0 ≤ Z0) (hc : 0 ≤ c) (hE : 0 ≤ E) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ Z0 + c * (k + 1)) :
    ∑ u ∈ S, m u * (E * ρ ^ idx u) ≤ E * (Z0 / (1 - ρ) + c / (1 - ρ) ^ 2) := by
  set K := (S.image idx).sup id + 1 with hK
  have hmaps : ∀ u ∈ S, idx u ∈ Finset.range K := by
    intro u hu
    rw [Finset.mem_range, hK, Nat.lt_succ_iff]
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem idx hu)
  have h1 : ∑ u ∈ S, m u * (E * ρ ^ idx u) =
      ∑ k ∈ Finset.range K, E * ρ ^ k * ∑ u ∈ S.filter (fun u => idx u = k), m u := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.1 hu).2]; ring
  rw [h1]
  have hρn : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hs1 := summable_geometric_of_lt_one hρ0 hρ1
  have hs2 : Summable fun n : ℕ => (n : ℝ) * ρ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hρn
  have hg1 : ∑ k ∈ Finset.range K, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [one_div, ← tsum_geometric_of_lt_one hρ0 hρ1]
    exact hs1.sum_le_tsum _ fun k _ => by positivity
  have hg2 : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ρ ^ k ≤ 1 / (1 - ρ) ^ 2 := by
    have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * ρ ^ n := by
      simpa [add_mul] using hs2.add hs1
    have ht : ∑' n : ℕ, ((n : ℝ) + 1) * ρ ^ n = 1 / (1 - ρ) ^ 2 := by
      simp_rw [add_mul, one_mul]
      rw [hs2.tsum_add hs1, (hasSum_coe_mul_geometric_of_norm_lt_one hρn).tsum_eq,
        tsum_geometric_of_lt_one hρ0 hρ1]
      have : (1 - ρ) ≠ 0 := by linarith
      field_simp; ring
    rw [← ht]
    exact hsum.sum_le_tsum _ fun k _ => by positivity
  calc ∑ k ∈ Finset.range K, E * ρ ^ k * ∑ u ∈ S.filter (fun u => idx u = k), m u
      ≤ ∑ k ∈ Finset.range K, E * ρ ^ k * (Z0 + c * (k + 1)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZ k) (by positivity)
    _ = E * (Z0 * ∑ k ∈ Finset.range K, ρ ^ k + c * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ρ ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ E * (Z0 * (1 / (1 - ρ)) + c * (1 / (1 - ρ) ^ 2)) := by gcongr
    _ = _ := by ring

-- ===== zs_fact =====

theorem pd_log_pos {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) (T : ℝ) :
    0 < Real.log (B T / 0.355) := by
  apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [hp.B_ge T]

theorem lt_Jl_aux {T0 : ℝ} (_h : 0 ≤ T0) : T0 < Jl T0 * 3.48 := by
  unfold Jl; push_cast
  have := Nat.lt_floor_add_one (T0 / 3.48)
  rw [div_lt_iff₀ (by norm_num)] at this; linarith

theorem log_ratio_pos_aux {r : ℝ} (hr : 0 < r) (hr10 : r < 10) : 0 < Real.log (10 / r) :=
  Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)

theorem norm_cpow_x_aux {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖(x : ℂ) ^ s‖ = x ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx s

/-- **The sum over zeros** (generic). -/
theorem zs_fact {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ)
    (hcls : ∀ T : ℝ, ∀ u ∈ zerosRectD f T, f u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)))
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hG : ∀ ρ : ℂ, f ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    (M : ℂ → ℂ) {G0 : ℝ} (hM0 : ‖M 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, M (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖M s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ‖∑ u ∈ zerosRectD f T, (multRectD f T u : ℂ) * (M u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g B 0 + √x * E1g B T0 Q1 Q2 + x * E2g B κ T0 EB' EA' ρB ρA := by
  set Z := zerosRectD f T with hZ
  set m : ℂ → ℝ := fun u => (multRectD f T u : ℝ) with hmdef
  have hm : ∀ u, 0 ≤ m u := fun u => Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have hT00 : 0 < T0 := by linarith
  have h1 : ‖∑ u ∈ Z, (multRectD f T u : ℂ) * (M u * (x : ℂ) ^ u)‖ ≤
      ∑ u ∈ Z, m u * (‖M u‖ * x ^ u.re) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_x_aux hx0]
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun u => u = 0),
    ← Finset.sum_filter_add_sum_filter_not (Z.filter fun u => ¬ u = 0) (fun u => |u.im| ≤ T0)]
  have hcases : ∀ u ∈ Z.filter (fun u => ¬ u = 0), f u = 0 ∧ 0 < u.re ∧ u.re < 1 := by
    intro u hu
    obtain ⟨huZ, hu0⟩ := Finset.mem_filter.1 hu
    obtain ⟨hL, hc⟩ := hcls T u huZ
    rcases hc with h | h
    · exact absurd h hu0
    · exact ⟨hL, h⟩
  have hG00 : 0 ≤ G0 := (norm_nonneg _).trans hM0
  -- the zero at `0`
  have hA : ∑ u ∈ Z.filter (fun u => u = 0), m u * (‖M u‖ * x ^ u.re) ≤ G0 * Z3g B 0 := by
    have hcount := smr_fact hp (Z.filter fun u => u = 0) (Finset.filter_subset _ _) 0
      (r := 3) (by norm_num) (by norm_num) (fun u hu => by
        rw [(Finset.mem_filter.1 hu).2]; norm_num)
    have hpt : ∀ u ∈ Z.filter (fun u => u = 0), m u * (‖M u‖ * x ^ u.re) ≤ m u * G0 := by
      intro u hu
      rw [(Finset.mem_filter.1 hu).2, Complex.zero_re, Real.rpow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left hM0 (hm 0)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    have : ∑ u ∈ Z.filter (fun u => u = 0), m u ≤ Z3g B 0 := by
      unfold Z3g; simpa using hcount
    exact mul_le_mul_of_nonneg_left this hG00
  -- zeros on the critical line, `|γ| ≤ T₀`
  have hB : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0),
      m u * (‖M u‖ * x ^ u.re) ≤ √x * E1g B T0 Q1 Q2 := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, u.re = 1 / 2 := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      obtain ⟨hL, hr1, hr2⟩ := hcases u hu1
      exact hG u hL hr1 hr2 hu2
    have him : ∀ u ∈ S, |u.im| ≤ T0 := fun u hu => (Finset.mem_filter.1 hu).2
    have heq : ∀ u ∈ S, m u * (‖M u‖ * x ^ u.re) = √x * (m u * ‖F u.im‖) := by
      intro u hu
      have hu' : u = ((1 / 2 : ℝ) : ℂ) + (u.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre u hu]
      rw [hre u hu, ← Real.sqrt_eq_rpow, ← hMF u.im, ← hu']; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hJ := lt_Jl_aux hT00.le
    have hJh : 0 < (Jl T0 : ℝ) * 3.48 := by linarith
    have hZL0 : 0 ≤ ZLg B T0 :=
      div_nonneg (pd_log_pos hp _).le (log_ratio_pos_aux (by norm_num) (by norm_num)).le
    refine (sw_fact m (fun u _ => hm u) (h := 3.48) (by norm_num) (Jl T0) hJ him hZL0
      (fun k => clw_fact hp hT00.le S hSZ hre him k) hF hF').trans ?_
    unfold E1g
    refine mul_le_mul_of_nonneg_left ?_ hZL0
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
    have e : (Jl T0 : ℝ) * 3.48 - -(Jl T0 * 3.48) = 2 * (Jl T0 * 3.48) := by ring
    have i1 := iv_fact hFc hF2 hQ1 hFQ (a := -(Jl T0 * 3.48))
      (b := Jl T0 * 3.48) (by linarith)
    have i2 := iv_fact hF' hF2' hQ2 hFQ' (a := -(Jl T0 * 3.48))
      (b := Jl T0 * 3.48) (by linarith)
    rw [e] at i1 i2
    have := mul_le_mul_of_nonneg_left i1 (by positivity : (0:ℝ) ≤ 1 / 3.48)
    linarith
  -- zeros above `T₀`
  have hC : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0),
      m u * (‖M u‖ * x ^ u.re) ≤ x * E2g B κ T0 EB' EA' ρB ρA := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1 := fun u hu => (hcases u (Finset.mem_filter.1 hu).1).2
    have him : ∀ u ∈ S, T0 < |u.im| := fun u hu => not_le.1 (Finset.mem_filter.1 hu).2
    set idx : ℂ → ℕ := fun u => ⌊(|u.im| - T0) / 4.4⌋₊ with hidx
    have hpt : ∀ u ∈ S, m u * (‖M u‖ * x ^ u.re) ≤
        x * (m u * (EB' * ρB ^ idx u) + m u * (EA' * ρA ^ idx u)) := by
      intro u hu
      obtain ⟨hr1, hr2⟩ := hre u hu
      have hGb := htail u hr1 hr2 (him u hu)
      have hxr : x ^ u.re ≤ x := by
        calc x ^ u.re ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hr2.le
          _ = x := Real.rpow_one x
      have hGn := norm_nonneg (M u)
      calc m u * (‖M u‖ * x ^ u.re) ≤ m u * ((EB' * ρB ^ idx u + EA' * ρA ^ idx u) * x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hGb hxr (Real.rpow_nonneg hx0.le _) (hGn.trans hGb)) (hm u)
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    rw [Finset.sum_add_distrib]
    have hZw : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ 2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) :=
      fun k => ctw_fact hp hT00 S hSZ hre him k
    have hZ3 : 0 ≤ Z3g B T0 :=
      div_nonneg (pd_log_pos hp _).le (log_ratio_pos_aux (by norm_num) (by norm_num)).le
    have hc3 : 0 ≤ c3g κ T0 :=
      div_nonneg (div_nonneg (mul_nonneg hp.κ_nonneg (by norm_num)) hT00.le)
        (log_ratio_pos_aux (by norm_num) (by norm_num)).le
    have g1 := geom_fact m (fun u _ => hm u) idx (Z0 := 2 * Z3g B T0) (c := 2 * c3g κ T0)
      (E := EB') (ρ := ρB) (by linarith) (by linarith) hEB hρB0 hρB1 (fun k => by
        have := hZw k; linarith)
    have g2 := geom_fact m (fun u _ => hm u) idx (Z0 := 2 * Z3g B T0) (c := 2 * c3g κ T0)
      (E := EA') (ρ := ρA) (by linarith) (by linarith) hEA hρA0 hρA1 (fun k => by
        have := hZw k; linarith)
    unfold E2g
    linarith
  linarith

end Helfgott.IZ


namespace Helfgott.IZ

theorem EB_nonneg {T0 : ℝ} (h : 0 ≤ T0) : 0 ≤ EB T0 := by unfold EB; positivity

theorem EA_nonneg (T0 δ : ℝ) : 0 ≤ EA T0 δ := by
  unfold EA; split_ifs with h <;> positivity

theorem rhoB_lt_one_l : rhoB < 1 := by
  unfold rhoB; rw [Real.exp_lt_one_iff]; norm_num

theorem rhoA_lt_one_l (δ : ℝ) : rhoA δ < 1 := by
  unfold rhoA; rw [Real.exp_lt_one_iff]
  have h2 : 0 < π * (abs (δ) + 1) := by positivity
  have h3 : 0 < 1.93 * 4.4 / (π * (abs (δ) + 1)) := div_pos (by norm_num) (by positivity)
  linarith

theorem norm_G_tail_floor {δ T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {s : ℂ} (hr1 : -1 ≤ s.re)
    (hr2 : s.re ≤ 1) (hτ : T0 < |s.im|) :
    ‖Gr s δ 0‖ ≤ EB T0 * rhoB ^ ⌊(|s.im| - T0) / 4.4⌋₊ +
      EA T0 δ * rhoA δ ^ ⌊(|s.im| - T0) / 4.4⌋₊ := by
  have hT00 : 0 < T0 := by linarith [le_max_right (10 * π * |δ|) 50]
  set k := ⌊(|s.im| - T0) / 4.4⌋₊ with hk
  have hkle : (k : ℝ) * 4.4 ≤ |s.im| - T0 := by
    have h0 : 0 ≤ (|s.im| - T0) / 4.4 := div_nonneg (by linarith) (by norm_num)
    have := Nat.floor_le h0
    rwa [le_div_iff₀ (by norm_num)] at this
  have hGt := C1.2.2.2.2 s δ hr1 hr2 hT0 hτ.le
  have hB' : Real.exp (-0.1398 * (|s.im| - T0)) ≤ rhoB ^ k := by
    unfold rhoB; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    nlinarith
  have hA' : EA T0 δ * Real.exp (-1.93 * ((|s.im| - T0) / (π * |δ|))) ≤ EA T0 δ * rhoA δ ^ k := by
    by_cases hδ : δ = 0
    · unfold EA; simp [hδ]
    · refine mul_le_mul_of_nonneg_left ?_ (EA_nonneg T0 δ)
      unfold rhoA; rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have hδ0 : 0 < |δ| := abs_pos.2 hδ
      have hP : 0 < π * |δ| := by positivity
      have h1 : (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (|s.im| - T0) / (π * |δ|) := by
        calc (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (k : ℝ) * 4.4 / (π * |δ|) := by
              apply div_le_div_of_nonneg_left (by positivity) hP; nlinarith [Real.pi_pos]
          _ ≤ _ := div_le_div_of_nonneg_right hkle hP.le
      have e : (k : ℝ) * -(1.93 * 4.4 / (π * (|δ| + 1))) =
          -1.93 * ((k : ℝ) * 4.4 / (π * (|δ| + 1))) := by ring
      rw [e]; nlinarith
  have := mul_le_mul_of_nonneg_left hB' (EB_nonneg hT00.le)
  linarith

theorem mellin_fδ_eq (δ : ℝ) (s : ℂ) : mellin (fδ δ) s = Gr s δ 0 := by
  rw [show Gr s δ 0 = ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) *
      (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)) from ?_]
  · rw [mellin]; rfl
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
  simp only [Gr, Jr, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  have e1 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 := by
    rw [show s + 1 = (s - 1) + 2 by ring, Complex.cpow_add _ _ ht']
    norm_cast
  rw [e1]; push_cast; rw [Complex.exp_add]; ring_nf

end Helfgott.IZ

open Helfgott.IZ

theorem solution :
    ∀ (delta : ℝ) {x : ℝ}, 1 ≤ x → ∀ {T0 : ℝ}, max (10 * π * |delta|) 50 ≤ T0 →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2) →
      (∃ Tk : ℕ → ℝ, (∀ k : ℕ, Tk k ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) ∧
        Filter.Tendsto (fun k => ∑ u ∈ zerosRectD zetaF (Tk k),
            (multRectD zetaF (Tk k) u : ℂ) * (mellin (fδ delta) u * (x : ℂ) ^ u)) Filter.atTop
          (nhds (mellin (fδ delta) 1 * x - SsumG (1 : DirichletCharacter ℂ 1) (fδ delta) x -
            (1 / (2 * π) : ℂ) * ∫ y : ℝ, hZeta (fδ delta) x (((- 1 / 2 : ℝ) : ℂ) + y * I)))) →
      ‖SsumG (1 : DirichletCharacter ℂ 1) (fδ delta) x - mellin (fδ delta) 1 * x‖ ≤ errZc T0 delta x * x := by
  intro delta x hx T0 hT0 hRH hEF
  have hx0 : 0 < x := by linarith
  have h50 : 50 ≤ T0 := (le_max_right _ _).trans hT0
  have hT00 : 0 < T0 := by linarith
  obtain ⟨Tk, hTk, hlim⟩ := hEF
  set I0 : ℂ := ∫ y : ℝ, hZeta (fδ delta) x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have hG : ∀ ρ : ℂ, zetaF ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2 := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
    have : riemannZeta ρ = 0 := by
      rw [C1.1.2.2.2.2.2 ρ hρ1] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h) hρ1
      · exact h
    exact hRH ρ this h1 h2 h3
  have hbound : ∀ T : ℝ, ‖∑ u ∈ zerosRectD zetaF T, (multRectD zetaF T u : ℂ) *
      (mellin (fδ delta) u * (x : ℂ) ^ u)‖ ≤
      112 * Z3g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) 0 + √x * E1g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) T0 (2 * π * 0.6647) (2 * π * 0.1707) +
        x * E2g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) 10 T0 (EB T0) (EA T0 delta) rhoB (rhoA delta) := by
    intro T
    refine IZ.zs_fact polyDatum_zeta2_book
      (fun T u hu => ⟨C1.2.1 T u hu, C1.2.2.1 hu⟩)
      h50 hG (mellin (fδ delta)) (G0 := 112)
      (by rw [mellin_fδ_eq]; simpa using C1.2.2.2.1 0 delta (by simp) (by simp))
      (F := fline delta) (F' := flineD delta) (fun t => by rw [mellin_fδ_eq]; rfl)
      (C2.1 delta) (C2.2.1 delta) (by positivity) (by positivity)
      (C2.2.2.1 delta) (C2.2.2.2.1 delta)
      (C2.2.2.2.2.1 delta) (C2.2.2.2.2.2.1 delta)
      (EB_nonneg hT00.le) (EA_nonneg T0 delta) (le_of_lt (Real.exp_pos _)) (rhoB_lt_one_l)
      (le_of_lt (Real.exp_pos _)) (rhoA_lt_one_l delta) (fun s h1 h2 h3 => by
        rw [mellin_fδ_eq]
        exact norm_G_tail_floor hT0 (by linarith) h2.le h3) hx T
  have h1 : ‖mellin (fδ delta) 1 * x - SsumG (1 : DirichletCharacter ℂ 1) (fδ delta) x -
      (1 / (2 * π) : ℂ) * I0‖ ≤
      112 * Z3g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) 0 + √x * E1g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) T0 (2 * π * 0.6647) (2 * π * 0.1707) +
        x * E2g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) 10 T0 (EB T0) (EA T0 delta) rhoB (rhoA delta) :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hbound (Tk k)
  have hB21 : Z3g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) 0 = Z3c BPz2c 0 := by
    simp [Z3g, Z3c, BPz2c]
  have hB22 : E1g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) T0 (2 * π * 0.6647) (2 * π * 0.1707) =
      E1c BPz2c T0 (2 * π * 0.6647) (2 * π * 0.1707) := by
    simp only [E1g, E1c, ZLg, ZLc, Jl, Jlc]
    rw [BPz2c]
  have hB23 : E2g (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) 10 T0 (EB T0) (EA T0 delta) rhoB (rhoA delta) =
      E2c BPz2c 10 T0 (EB T0) (EA T0 delta) rhoB (rhoA delta) := by
    simp only [E2g, E2c, Z3g, Z3c, c3g, c3c]
    rw [BPz2c]
  rw [hB21, hB22, hB23] at h1
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * Vzc delta / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (C2.2.2.2.2.2.2.2 delta hx0) (by positivity)
  have e : SsumG (1 : DirichletCharacter ℂ 1) (fδ delta) x - mellin (fδ delta) 1 * x =
      -((mellin (fδ delta) 1 * x - SsumG (1 : DirichletCharacter ℂ 1) (fδ delta) x -
        (1 / (2 * π) : ℂ) * I0) + (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold errZc E2c E1c Z3c c3c
  have hs0 : 0 < √x := Real.sqrt_pos.2 hx0
  have hs : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hrp : x ^ (-(1 / 2) : ℝ) = 1 / √x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  set s := √x with hs_def
  rw [← hs]
  field_simp
  ring
