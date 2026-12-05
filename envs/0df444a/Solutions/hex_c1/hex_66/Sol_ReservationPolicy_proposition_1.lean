-- Prove2me | solution 1 for ReservationPolicy.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:48:41.09429+00:00
-- url     : https://prove2.me/submissions/a7383ebe-5f3b-4b05-973b-562237ddbb9f

import Mathlib
import Definitions.hex_bd.hex_6f.Def_ReservationPolicy_Params_Valid
import Definitions.hex_83.hex_fd.Def_ReservationPolicy_IsInvestBenchmark
import Definitions.hex_01.hex_68.Def_ReservationPolicy_IsNoInvestBenchmark
import Definitions.hex_08.hex_ab.Def_ReservationPolicy_Params_kappaHat
import Theorems.hex_b4.hex_e7.Thm_ReservationPolicy_eq_4
import Theorems.hex_74.hex_fd.Thm_ReservationPolicy_eq_11
import Theorems.hex_d3.hex_a0.Thm_ReservationPolicy_eq_26_27
import Theorems.hex_de.hex_a8.Thm_ReservationPolicy_eq_28
import Theorems.hex_27.hex_67.Thm_ReservationPolicy_eq_32

open MeasureTheory

namespace ReservationPolicy

lemma eq45_noise_apply (S : Set ℝ) :
    noise S = 2⁻¹ * volume (S ∩ Set.Icc (-1 : ℝ) 1) := by
  simp [noise, Measure.restrict_apply' measurableSet_Icc]

lemma eq45_abs_lt (m d : ℝ) (h0 : 0 < admitProb m d) (h1 : admitProb m d < 1) :
    |d - m| < 1 := by
  rw [abs_lt]
  unfold admitProb at h0 h1
  rw [measureReal_def, eq45_noise_apply] at h0 h1
  constructor
  · by_contra hc
    rw [not_lt] at hc
    have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ {ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1 := by
      intro ε hε
      exact ⟨by simp only [Set.mem_ofPred_eq]; linarith [hε.1], hε.1.le, hε.2⟩
    have hsub2 : {ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.inter_subset_right
    have hv1 := measure_mono (μ := volume) hsub
    have hv2 := measure_mono (μ := volume) hsub2
    rw [Real.volume_Ioc] at hv1
    rw [Real.volume_Icc] at hv2
    norm_num at hv1 hv2
    have heq : volume ({ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1) = 2 := le_antisymm hv2 hv1
    rw [heq] at h1
    norm_num at h1
  · by_contra hc
    rw [not_lt] at hc
    have hemp : {ε | d < m + ε} ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
      ext ε
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h _ h2
      linarith
    rw [hemp] at h0
    simp at h0

lemma eq45_admit (m d : ℝ) (h0 : 0 < admitProb m d) (h1 : admitProb m d < 1) :
    admitProb m d = (1 - d + m) / 2 :=
  eq_4 m d (eq45_abs_lt m d h0 h1)

/-- The accepted proof of the milestone `eq_45`, copied in. -/
theorem p1_eq_45 (P : Params) (hP : P.Valid) :
    P.kappaDoubleHat < P.kappaStar ∧
    ((∃ b, IsNoInvestBenchmark P b) ↔ P.kappaDoubleHat ≤ P.κ) ∧
    ∀ b, IsNoInvestBenchmark P b →
      b.ex = P.ϕ * (1 - P.z) / (4 * P.k - P.ϕ ^ 2) ∧
      b.ey = P.ϕ * (1 - P.z) / (4 * P.k - P.ϕ ^ 2) ∧
      admitProb (P.ϕ * b.ex) b.d = P.z ∧ admitProb (P.ϕ * b.ey) b.d = P.z := by
  have h11 := eq_11 P hP
  obtain ⟨k, ϕ, α, z, κ⟩ := P
  obtain ⟨hk, hϕ0, hϕ1, hα0, hα1, hκ, hzlo, hz⟩ := hP
  simp only [Params.kappaStar, Params.kappaDoubleHat] at *
  have hA : 0 < 4 * k - ϕ ^ 2 := by nlinarith
  have hB : 0 < 8 * k - ϕ ^ 2 := by nlinarith
  have hϕ2 : 0 < 1 - ϕ ^ 2 := by nlinarith
  have hk0 : 0 < k := by linarith
  have hAne : 4 * k - ϕ ^ 2 ≠ 0 := hA.ne'
  have hBne : 8 * k - ϕ ^ 2 ≠ 0 := hB.ne'
  have hkne : k ≠ 0 := hk0.ne'
  have hAne' : k * 4 - ϕ ^ 2 ≠ 0 := by rw [mul_comm]; exact hAne
  have hBne' : k * 8 - ϕ ^ 2 ≠ 0 := by rw [mul_comm]; exact hBne
  have hz0 : 0 < z := lt_trans (div_pos (by positivity) (mul_pos (by linarith) hA)) hzlo
  -- every no-investment benchmark has these values
  have char : ∀ b, IsNoInvestBenchmark ⟨k, ϕ, α, z, κ⟩ b →
      b.ex = ϕ * (1 - z) / (4 * k - ϕ ^ 2) ∧ b.ey = b.ex ∧
      b.d = (1 - z) * (8 * k - ϕ ^ 2) / (4 * k - ϕ ^ 2) - 1 ∧
      b.rx = 4 * k * (1 - z) / (4 * k - ϕ ^ 2) ∧
      admitProb (ϕ * b.ex) b.d = z ∧ admitProb (ϕ * b.ey) b.d = z := by
    rintro b ⟨hgx, hgy, hclr, -⟩
    obtain ⟨hmx, hex, hrx⟩ := ((h11 b.d).2 _ _).1 hgx
    obtain ⟨hmy, hey, -⟩ := ((h11 b.d).2 _ _).1 hgy
    have hpx := eq45_admit _ _ hmx.2.1 hmx.2.2
    have hexy : b.ey = b.ex := by rw [hex, hey]
    simp only at hclr hpx hex hrx
    rw [hexy] at hclr ⊢
    have hpz : admitProb (ϕ * b.ex) b.d = z := by linear_combination -hclr
    have hex' : b.ex * (8 * k - ϕ ^ 2) = (1 + b.d) * ϕ := by
      rw [hex]; field_simp
    have hd1 : (1 + b.d) * (4 * k - ϕ ^ 2) = (1 - z) * (8 * k - ϕ ^ 2) := by
      rw [hpz] at hpx
      linear_combination (8 * k - ϕ ^ 2) * hpx + (ϕ / 2) * hex'
    have hd : b.d = (1 - z) * (8 * k - ϕ ^ 2) / (4 * k - ϕ ^ 2) - 1 := by
      rw [eq_sub_iff_add_eq, eq_div_iff hA.ne']; linarith
    have hexv : b.ex = ϕ * (1 - z) / (4 * k - ϕ ^ 2) := by
      rw [hex, hd]; field_simp; ring
    refine ⟨hexv, rfl, hd, ?_, hpz, hpz⟩
    rw [hrx, hexv, hd]; field_simp; ring
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hD : 0 < ϕ ^ 2 + 4 * k * (8 * k - 1 - α - (2 - α) * ϕ ^ 2) := by
      nlinarith [mul_pos (mul_pos hk0 hϕ2) (sub_pos.2 hα1), mul_pos (by linarith : (0:ℝ) < 4 * k - 1) hB]
    have hlt : ϕ ^ 2 + 4 * k * (8 * k - 1 - α - (2 - α) * ϕ ^ 2) <
        (8 * k - ϕ ^ 2) * (4 * k - ϕ ^ 2) := by
      nlinarith [mul_pos hϕ2 (by nlinarith : (0:ℝ) < 4 * k * (1 + α) - ϕ ^ 2)]
    have hc : 0 < k * (1 - z) ^ 2 * (1 - ϕ ^ 2) := by
      have : 0 < 1 - z := by linarith
      positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq : (ϕ ^ 2 + 4 * k * (8 * k - 1 - α - (2 - α) * ϕ ^ 2)) ^ 2 <
        ((8 * k - ϕ ^ 2) * (4 * k - ϕ ^ 2)) ^ 2 := by
      exact pow_lt_pow_left₀ hlt hD.le (by norm_num)
    nlinarith [mul_lt_mul_of_pos_left hsq hc]
  · rintro ⟨b, hb⟩
    obtain ⟨hex, -, hd, hrx, hpx, -⟩ := char b hb
    have hno := hb.2.2.2
    have hdiff : b.d - (1 - z) / (4 * k - ϕ ^ 2) =
        (1 - z) * (8 * k - ϕ ^ 2 - 1) / (4 * k - ϕ ^ 2) - 1 := by
      rw [hd]; field_simp; ring
    have habs : |b.d - (1 - z) / (4 * k - ϕ ^ 2)| < 1 := by
      rw [hdiff, abs_lt]
      constructor
      · have : 0 < (1 - z) * (8 * k - ϕ ^ 2 - 1) / (4 * k - ϕ ^ 2) := by
          apply div_pos _ hA; apply mul_pos <;> nlinarith
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hA]; nlinarith
    have hp' := eq_4 _ _ habs
    have hmem : (1 - z) / (4 * k - ϕ ^ 2) ∈ investEfforts b.d :=
      ⟨div_nonneg (by linarith) hA.le, by rw [hp']; linarith [(abs_lt.1 habs).2],
        by rw [hp']; linarith [(abs_lt.1 habs).1]⟩
    have h := hno _ hmem
    simp only [payoffInvest, payoffPlain] at h
    rw [hp', hpx] at h
    have key : (1 - b.d + (1 - z) / (4 * k - ϕ ^ 2)) / 2 * b.rx -
        k * ((1 - z) / (4 * k - ϕ ^ 2)) ^ 2 - (z * b.rx - k * b.ex ^ 2) =
        k * (1 - z) ^ 2 * (1 - ϕ ^ 2) / (4 * k - ϕ ^ 2) ^ 2 := by
      rw [hd, hrx, hex]; field_simp; ring
    linarith
  · intro hκ'
    obtain ⟨e0, he0⟩ : ∃ x : ℝ, x = ϕ * (1 - z) / (4 * k - ϕ ^ 2) := ⟨_, rfl⟩
    obtain ⟨d0, hd0⟩ : ∃ x : ℝ, x = (1 - z) * (8 * k - ϕ ^ 2) / (4 * k - ϕ ^ 2) - 1 := ⟨_, rfl⟩
    obtain ⟨r0, hr0⟩ : ∃ x : ℝ, x = 4 * k * (1 - z) / (4 * k - ϕ ^ 2) := ⟨_, rfl⟩
    have hde : d0 - ϕ * e0 = 1 - 2 * z := by rw [hd0, he0]; field_simp; ring
    have habs0 : |d0 - ϕ * e0| < 1 := by rw [hde, abs_lt]; constructor <;> linarith
    have hp0 : admitProb (ϕ * e0) d0 = z := by rw [eq_4 _ _ habs0]; linarith
    have hmem0 : e0 ∈ plainEfforts ⟨k, ϕ, α, z, κ⟩ d0 :=
      ⟨by rw [he0]; exact div_nonneg (mul_nonneg hϕ0.le (by linarith)) hA.le,
        by simp only; rw [hp0]; exact hz0, by simp only; rw [hp0]; linarith⟩
    have hg : PlainGroup ⟨k, ϕ, α, z, κ⟩ e0 d0 r0 :=
      ((h11 d0).2 _ _).2 ⟨hmem0, by rw [he0, hd0]; field_simp; ring,
        by rw [hr0, hd0, he0]; field_simp; ring⟩
    refine ⟨⟨e0, e0, d0, r0, r0⟩, hg, hg, by simp only; rw [hp0]; ring, ?_⟩
    intro e he
    simp only [payoffInvest, payoffPlain]
    rw [eq45_admit e d0 he.2.1 he.2.2, hp0]
    have key : (1 - d0) / 2 * r0 + r0 ^ 2 / (16 * k) - (z * r0 - k * e0 ^ 2) =
        k * (1 - z) ^ 2 * (1 - ϕ ^ 2) / (4 * k - ϕ ^ 2) ^ 2 := by
      rw [hd0, hr0, he0]; field_simp; ring
    have hsq : (1 - d0) / 2 * r0 + r0 ^ 2 / (16 * k) - ((1 - d0 + e) / 2 * r0 - k * e ^ 2) =
        k * (e - r0 / (4 * k)) ^ 2 := by
      field_simp; ring
    have : 0 ≤ k * (e - r0 / (4 * k)) ^ 2 := by positivity
    linarith
  · intro b hb
    obtain ⟨hex, hexy, -, -, hpx, hpy⟩ := char b hb
    exact ⟨hex, hexy ▸ hex, hpx, hpy⟩

lemma p1_exists (P : Params) (hP : P.Valid) (hκ : P.κ ≤ P.kappaStar) :
    ∃ b, IsInvestBenchmark P b := by
  have h11 := eq_11 P hP
  obtain ⟨hr0, hr1, hr2, -⟩ := eq_28 P hP
  have h32 := eq_32 P hP
  obtain ⟨hk, hϕ0, hϕ1, hα0, hα1, -, -, hz⟩ := hP
  have hB : 0 < 8 * P.k - P.ϕ ^ 2 := by nlinarith
  have hC : 0 < 8 * P.k - 1 := by linarith
  have hD : 0 < (8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) -
      P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1) := by
    nlinarith [mul_pos (mul_pos hC (sub_pos.2 hα1)) (by nlinarith : (0:ℝ) < 8 * P.k - 2 * P.ϕ ^ 2),
      mul_pos hα0 (by linarith : (0:ℝ) < 8 * P.k - 2), hB]
  have hden : 0 < 32 * P.k ^ 2 + P.ϕ ^ 2 -
      4 * P.k * (1 + 2 * P.ϕ ^ 2 + P.α * (1 - P.ϕ ^ 2)) := by nlinarith
  set D := (8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) -
      P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1) with hDdef
  set ex := 2 * (1 - P.z) * (8 * P.k - P.ϕ ^ 2) / D with hex
  set ey := 2 * (1 - P.z) * (8 * P.k - 1) * P.ϕ / D with hey
  set d := P.dStar with hd
  have hDne : D ≠ 0 := hD.ne'
  have hX : (1 - d + ex) / 2 = P.rhoXStar := by
    have := hden.ne'
    rw [hd, hex, Params.dStar, Params.rhoXStar, ← hDdef]
    rw [div_eq_div_iff (by norm_num) this]
    field_simp
    ring
  have hY : (1 - d + P.ϕ * ey) / 2 = P.rhoYStar := by
    have := hden.ne'
    rw [hd, hey, Params.dStar, Params.rhoYStar, ← hDdef]
    rw [div_eq_div_iff (by norm_num) this]
    field_simp
    ring
  have hex1 : ex = (1 + d) / (8 * P.k - 1) := by
    rw [hd, hex, Params.dStar, ← hDdef]
    field_simp
    ring
  have hey1 : ey = (1 + d) * P.ϕ / (8 * P.k - P.ϕ ^ 2) := by
    rw [hd, hey, Params.dStar, ← hDdef]
    field_simp
    ring
  have hax : |d - ex| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hay : |d - P.ϕ * ey| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hpx : admitProb ex d = P.rhoXStar := by rw [eq_4 _ _ hax, hX]
  have hpy : admitProb (P.ϕ * ey) d = P.rhoYStar := by rw [eq_4 _ _ hay, hY]
  have hex0 : 0 ≤ ex := by rw [hex]; apply div_nonneg _ hD.le; nlinarith
  have hey0 : 0 ≤ ey := by
    rw [hey]
    exact div_nonneg (mul_pos (mul_pos (mul_pos two_pos (by linarith)) hC) hϕ0).le hD.le
  have hgx : InvestGroup P ex d ((1 + d + ex) / 2) :=
    ((h11 d).1 _ _).2 ⟨⟨hex0, by rw [hpx]; linarith, by rw [hpx]; exact hr2⟩, hex1, rfl⟩
  have hgy : PlainGroup P ey d ((1 + d + P.ϕ * ey) / 2) :=
    ((h11 d).2 _ _).2 ⟨⟨hey0, by rw [hpy]; exact hr0, by rw [hpy]; linarith⟩, hey1, rfl⟩
  have hcand : IsInvestCandidate P ⟨ex, ey, d, (1 + d + ex) / 2, (1 + d + P.ϕ * ey) / 2⟩ := by
    refine ⟨hgx, hgy, ?_⟩
    simp only [Benchmark.rhoX, Benchmark.rhoY]
    rw [hpx, hpy, Params.rhoXStar, Params.rhoYStar]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden.ne']
    ring
  exact ⟨_, hcand, (h32 _ hcand).1 hκ⟩

theorem p1_main (P : Params) (hP : P.Valid) (hκ : P.κ < P.kappaHat) :
    (∃ b, IsInvestBenchmark P b) ∧
    (∀ b, ¬ IsNoInvestBenchmark P b) ∧
    ∀ b, IsInvestBenchmark P b →
      b.ex = 2 * (1 - P.z) * (8 * P.k - P.ϕ ^ 2) /
        ((8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) - P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1)) ∧
      b.ey = 2 * (1 - P.z) * (8 * P.k - 1) * P.ϕ /
        ((8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) - P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1)) := by
  have h45 := p1_eq_45 P hP
  have hκ2 : P.κ < P.kappaDoubleHat := lt_of_lt_of_le hκ (min_le_left _ _)
  refine ⟨p1_exists P hP (le_of_lt (hκ2.trans h45.1)), fun b hb => ?_, fun b hb => ?_⟩
  · exact absurd (h45.2.1.1 ⟨b, hb⟩) (not_le.2 hκ2)
  · obtain ⟨-, h1, h2⟩ := eq_26_27 P hP b hb.1
    exact ⟨h1, h2⟩

end ReservationPolicy

theorem solution (P : ReservationPolicy.Params) (hP : P.Valid) (hκ : P.κ < P.kappaHat) :
    (∃ b, ReservationPolicy.IsInvestBenchmark P b) ∧
    (∀ b, ¬ ReservationPolicy.IsNoInvestBenchmark P b) ∧
    ∀ b, ReservationPolicy.IsInvestBenchmark P b →
      b.ex = 2 * (1 - P.z) * (8 * P.k - P.ϕ ^ 2) /
        ((8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) - P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1)) ∧
      b.ey = 2 * (1 - P.z) * (8 * P.k - 1) * P.ϕ /
        ((8 * P.k - P.ϕ ^ 2) * (8 * P.k - 1 - P.α) - P.ϕ ^ 2 * (1 - P.α) * (8 * P.k - 1)) :=
  ReservationPolicy.p1_main P hP hκ
