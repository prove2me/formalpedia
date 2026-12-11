-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_not_sameLeaf_of_short_interval
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:45:13.528797+00:00
-- url     : https://prove2.me/submissions/ac4e4c12-c1bd-4c79-b0a3-30ff91762479

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_05.hex_16.Thm_FiniteEnergyPlane_exists_leafExitMap
import Theorems.hex_a4.hex_7d.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds



/-! Child N of Q 49367b17: short boundary arcs of normalized disks miss a fixed fraction of the leaves. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem gbqN_ccwLoop_periodic (t : ℝ) (n : ℤ) : ccwLoop 1 (t + n) = ccwLoop 1 t := by
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + n) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + n * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem gbqN_exists_ccwLoop_eq (z : ℂ) (hz : ‖z‖ = 1) : ∃ t : ℝ, ccwLoop 1 t = z := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  conv_rhs => rw [← h]
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  congr 1; push_cast; field_simp

theorem gbqN_norm_ccwLoop_sub (x y : ℝ) : ‖ccwLoop 1 x - ccwLoop 1 y‖ ≤ 2 * π * |x - y| := by
  have hxy : ccwLoop 1 x - ccwLoop 1 y =
      ccwLoop 1 y * (Complex.exp (Complex.I * ((2 * π * (x - y) : ℝ) : ℂ)) - 1) := by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hn : ‖ccwLoop 1 y‖ = 1 := by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hxy, norm_mul, hn, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, show 2 * π * (x - y) = (2 * π) * (x - y) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- A circle point is `ccwLoop 1 (θ + s)` with `s ∈ [0, 1)`. -/
theorem gbqN_exists_shift (z : ℂ) (hz : ‖z‖ = 1) (θ : ℝ) :
    ∃ s ∈ Ico (0 : ℝ) 1, ccwLoop 1 (θ + s) = z := by
  obtain ⟨t, rfl⟩ := gbqN_exists_ccwLoop_eq z hz
  refine ⟨Int.fract (t - θ), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  rw [Int.fract, show θ + (t - θ - ⌊t - θ⌋) = t + ((-⌊t - θ⌋ : ℤ) : ℝ) by push_cast; ring,
    gbqN_ccwLoop_periodic]

/-- A `1`-periodic map injective on `[0, 1)` identifies only points differing by an integer. -/
theorem gbqN_eq_int_of_eq {f : ℝ → ℂ} (hp : Function.Periodic f 1) (hi : InjOn f (Ico 0 1))
    {x y : ℝ} (h : f x = f y) : ∃ n : ℤ, x = y + n := by
  have hfr : ∀ z, f (Int.fract z) = f z := fun z => by
    rw [Int.fract, show z - (⌊z⌋ : ℝ) = z - (⌊z⌋ : ℤ) * (1 : ℝ) by ring, hp.sub_int_mul_eq]
  have := hi ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    (by rw [hfr, hfr, h])
  refine ⟨⌊x⌋ - ⌊y⌋, ?_⟩
  simp only [Int.fract] at this
  push_cast; linarith

/-- Two of `0, 1/4, 1/2` cannot both lie (mod 1) in an open interval of length `≤ 1/8`. -/
theorem gbqN_not_both (t₀ δ : ℝ) (hδ : δ ≤ 1 / 16) (a b : ℝ)
    (hab : ∀ n : ℤ, 1 / 4 ≤ |a - b + n|) :
    ¬ ((∃ n : ℤ, a + n ∈ Ioo (t₀ - δ) (t₀ + δ)) ∧ ∃ m : ℤ, b + m ∈ Ioo (t₀ - δ) (t₀ + δ)) := by
  rintro ⟨⟨n, hn1, hn2⟩, ⟨m, hm1, hm2⟩⟩
  have h := hab (n - m)
  have he : a - b + ((n - m : ℤ) : ℝ) = (a + n) - (b + m) := by push_cast; ring
  rw [he] at h
  have hlt : |(a + n) - (b + m)| < 1 / 4 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

theorem gbqN_dist_quarter (n : ℤ) : 1 / 4 ≤ |(0 : ℝ) - 1 / 4 + n| ∧ 1 / 4 ≤ |(1 / 4 : ℝ) - 1 / 2 + n|
    ∧ 1 / 4 ≤ |(0 : ℝ) - 1 / 2 + n| := by
  refine ⟨?_, ?_, ?_⟩ <;> rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith

theorem exists_pos_not_sameLeaf_of_short_interval_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ δ > 0, ∀ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ K u →
      HasDiskBoundary e z₀ K u c → SameLeaf e (c 0) q₁ → SameLeaf e (c (1 / 4)) q₂ →
      SameLeaf e (c (1 / 2)) q₃ → ∀ t₀ θ : ℝ, ∃ s ∈ Icc (0 : ℝ) (1 - δ),
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ¬ SameLeaf e (c t) (ccwLoop 1 (θ + s)) := by
  classical
  obtain ⟨⟨ρ, hemb, hnice⟩, -, hS, hL, -, -⟩ := id he
  obtain ⟨hz₀, hzero, -⟩ := hnice
  have hρ1 : 1 < ρ := hemb.2.1
  have hBρ : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ1
  have hKρ : K ⊆ ball 0 ρ := hK₁.trans hBρ
  have hV : charField e z₀ = 0 := (hzero z₀ (hBρ (ball_subset_closedBall hz₀))).2 rfl
  have hKz : ∀ z ∈ K, z ≠ z₀ := fun z hz h => hK₀ (h ▸ hz)
  have hKD : K ⊆ closedBall (0 : ℂ) 1 \ {z₀} := fun z hz => ⟨hK₁ hz, hKz z hz⟩
  obtain ⟨E, hEc, hEs, hEid, hEleaf, hEtr⟩ := exists_leafExitMap e hemb.1 z₀ hz₀ hV hL hS
  -- the gap
  set m : ℝ := min (min ‖q₁ - q₂‖ ‖q₂ - q₃‖) ‖q₁ - q₃‖ with hm
  have hmpos : 0 < m := lt_min (lt_min (norm_pos_iff.2 (sub_ne_zero.2 h₁₂))
    (norm_pos_iff.2 (sub_ne_zero.2 h₂₃))) (norm_pos_iff.2 (sub_ne_zero.2 h₁₃))
  set δ : ℝ := min (1 / 16) (m / 16) with hδdef
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδm : 2 * π * δ < m := by
    have h1 : δ ≤ m / 16 := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right Real.pi_le_four hδpos.le
    nlinarith
  refine ⟨δ, hδpos, ?_⟩
  intro u c hu hc hc₁ hc₂ hc₃ t₀ θ
  by_contra hcon
  push_neg at hcon
  -- the boundary curve is `C¹`, periodic and transverse
  obtain ⟨⟨-, hsm, hne, hhol, -, -⟩, hemb'⟩ := hu
  simp only [Finset.coe_empty, diff_empty] at hsm hne hhol
  have hcK : ∀ t, c t ∈ K := fun t => (hc.1 t).1
  have hbK : ∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K := by
    intro z hz
    obtain ⟨t, rfl⟩ := gbqN_exists_ccwLoop_eq z (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨c t, hcK t, (hc.1 t).2.symm⟩
  have hnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂ := by
    refine ⟨0, by simp, 1 / 2, by simp [mem_ball_zero_iff]; norm_num, fun h => ?_⟩
    have := hemb'.1 (by simp) (by simp [mem_closedBall_zero_iff]; norm_num) h
    norm_num at this
  obtain ⟨C, hC1, hCp, -, -, hpos, huniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ hemb K
    hK hKρ u hsm hne hhol hbK hnc
  have hcC : c = C := huniq c fun s => hc.1 s
  subst hcC
  set γ : ℝ → ℂ := fun t => E (c t) with hγdef
  have hγp : Function.Periodic γ 1 := fun t => by simp only [hγdef]; rw [hCp t]
  have hγi : InjOn γ (Ico 0 1) :=
    ((hEtr c hC1 (fun t => hK₁ (hcK t)) (fun t => hKz _ (hcK t))
      (fun t => (hpos t).ne')).2) hc.2
  have hγq : ∀ s q, SameLeaf e (c s) q → q ∈ sphere (0 : ℂ) 1 → γ s = q := by
    intro s q hs hq
    simp only [hγdef]
    rw [hEleaf _ q (hK₁ (hcK s)) (hKz _ (hcK s)) hs, hEid q hq]
  -- a good parameter `a` gives a circle point outside the covered arc
  have hout : ∀ (a : ℝ) (q : ℂ), (¬ ∃ n : ℤ, a + n ∈ Ioo (t₀ - δ) (t₀ + δ)) → γ a = q →
      q ∈ sphere (0 : ℂ) 1 → ∃ s ∈ Ioo (1 - δ) 1, ccwLoop 1 (θ + s) = q := by
    intro a q hgood hγa hq
    obtain ⟨s, ⟨hs0, hs1⟩, hsq⟩ := gbqN_exists_shift q (mem_sphere_zero_iff_norm.1 hq) θ
    refine ⟨s, ⟨?_, hs1⟩, hsq⟩
    by_contra hle
    push_neg at hle
    obtain ⟨t, ht, hst⟩ := hcon s ⟨hs0, hle⟩
    have h1 : γ t = q := by rw [hγq t _ hst (by rw [hsq]; exact hq)]; exact hsq
    obtain ⟨n, hn⟩ := gbqN_eq_int_of_eq hγp hγi (h1.trans hγa.symm)
    exact hgood ⟨n, by rw [← hn]; exact ht⟩
  -- two circle points outside the arc are close
  have hclose : ∀ q q' : ℂ, (∃ s ∈ Ioo (1 - δ) 1, ccwLoop 1 (θ + s) = q) →
      (∃ s ∈ Ioo (1 - δ) 1, ccwLoop 1 (θ + s) = q') → ‖q - q'‖ < m := by
    rintro q q' ⟨s, ⟨hs1, hs2⟩, rfl⟩ ⟨s', ⟨hs1', hs2'⟩, rfl⟩
    refine (gbqN_norm_ccwLoop_sub _ _).trans_lt (lt_of_le_of_lt ?_ hδm)
    have : |θ + s - (θ + s')| ≤ δ := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [Real.pi_pos]
  have hγ0 : γ 0 = q₁ := hγq 0 q₁ hc₁ hq₁
  have hγ1 : γ (1 / 4) = q₂ := hγq _ q₂ hc₂ hq₂
  have hγ2 : γ (1 / 2) = q₃ := hγq _ q₃ hc₃ hq₃
  have hd1 : ∀ n : ℤ, 1 / 4 ≤ |(0 : ℝ) - 1 / 4 + n| := fun n => (gbqN_dist_quarter n).1
  have hd2 : ∀ n : ℤ, 1 / 4 ≤ |(1 / 4 : ℝ) - 1 / 2 + n| := fun n => (gbqN_dist_quarter n).2.1
  have hd3 : ∀ n : ℤ, 1 / 4 ≤ |(0 : ℝ) - 1 / 2 + n| := fun n => (gbqN_dist_quarter n).2.2
  have hm12 : m ≤ ‖q₁ - q₂‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hm23 : m ≤ ‖q₂ - q₃‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hm13 : m ≤ ‖q₁ - q₃‖ := min_le_right _ _
  by_cases hb0 : ∃ n : ℤ, (0 : ℝ) + n ∈ Ioo (t₀ - δ) (t₀ + δ)
  · have hg1 : ¬ ∃ n : ℤ, (1 / 4 : ℝ) + n ∈ Ioo (t₀ - δ) (t₀ + δ) := fun h =>
      gbqN_not_both t₀ δ hδ16 0 (1 / 4) hd1 ⟨hb0, h⟩
    have hg2 : ¬ ∃ n : ℤ, (1 / 2 : ℝ) + n ∈ Ioo (t₀ - δ) (t₀ + δ) := fun h =>
      gbqN_not_both t₀ δ hδ16 0 (1 / 2) hd3 ⟨hb0, h⟩
    have := hclose q₂ q₃ (hout _ _ hg1 hγ1 hq₂) (hout _ _ hg2 hγ2 hq₃)
    linarith
  · by_cases hb1 : ∃ n : ℤ, (1 / 4 : ℝ) + n ∈ Ioo (t₀ - δ) (t₀ + δ)
    · have hg2 : ¬ ∃ n : ℤ, (1 / 2 : ℝ) + n ∈ Ioo (t₀ - δ) (t₀ + δ) := fun h =>
        gbqN_not_both t₀ δ hδ16 (1 / 4) (1 / 2) hd2 ⟨hb1, h⟩
      have := hclose q₁ q₃ (hout _ _ (by simpa using hb0) hγ0 hq₁) (hout _ _ hg2 hγ2 hq₃)
      linarith
    · have := hclose q₁ q₂ (hout _ _ (by simpa using hb0) hγ0 hq₁) (hout _ _ hb1 hγ1 hq₂)
      linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ δ > 0, ∀ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ K u →
      HasDiskBoundary e z₀ K u c → SameLeaf e (c 0) q₁ → SameLeaf e (c (1 / 4)) q₂ →
      SameLeaf e (c (1 / 2)) q₃ → ∀ t₀ θ : ℝ, ∃ s ∈ Icc (0 : ℝ) (1 - δ),
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ¬ SameLeaf e (c t) (ccwLoop 1 (θ + s)) :=
  exists_pos_not_sameLeaf_of_short_interval_aux H hH J hJ P e z₀ he K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃
