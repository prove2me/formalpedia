-- Prove2me | solution 1 for PrideGuilt.Supplement.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:11:33.796351+00:00
-- url     : https://prove2.me/submissions/9b6e0c23-cdf5-4129-a101-5975806cfa1b

import Mathlib
import Definitions.hex_b5.hex_fd.Def_PrideGuilt_Standing
import Definitions.hex_b9.hex_b7.Def_PrideGuilt_profit
import Definitions.hex_32.hex_e2.Def_PrideGuilt_Supplement_InOmega3

open PrideGuilt
open PrideGuilt.Supplement

open PrideGuilt

/-- **Proposition 4 (perfect recycling in `Ω₃`), with the base mission's demand constraint
`D ≥ 0`.**
Huang–Nguyen–Tseng–Chen–Kirshner, *Pride or Guilt?*, M&SOM 26(6) (2024), doi:10.1287/msom.2023.0721, Proposition 4, p.15 (PDF 16).

Under the standing assumptions, with `γ_P, γ_G > 0` and `(γ_P, γ_G) ∈ Ω₃`, the pair
`p* = (b₀(c_u + c_r − γ_G) − b₁γ_G − b₁I_G + 1)/(2b₀)`, `f* = c_r − γ_G` has nonnegative demand,
its profit is the greatest profit over all `(p, f) ∈ ℝ²` with `D(p, f) ≥ 0`, and it induces
perfect recycling, `τ*(f*) = 1`.

**Formalization Note.** "Optimally sets" is `IsGreatest` of the feasible profit set; no uniqueness
is claimed. `τ*` is the base mission's `tauStar` (the Lemma 1 formula), which gives `1` at the
endpoint `f = c_r − γ_G`; the claim is about that map, not about stability in the sense of
Definition 1 at this endpoint. -/
theorem solution (P : Params) (hP : Standing P) (γP γG : ℝ) (hγP : 0 < γP) (hγG : 0 < γG)
    (hΩ : InOmega3 P γP γG) :
    0 ≤ demand P γP γG
      ((P.b0 * (P.cu + cr P - γG) - P.b1 * γG - P.b1 * P.IG + 1) / (2 * P.b0)) (cr P - γG) ∧
    IsGreatest {π : ℝ | ∃ p f : ℝ, 0 ≤ demand P γP γG p f ∧ π = profit P γP γG p f}
      (profit P γP γG
        ((P.b0 * (P.cu + cr P - γG) - P.b1 * γG - P.b1 * P.IG + 1) / (2 * P.b0)) (cr P - γG)) ∧
    tauStar P γP γG (cr P - γG) = 1 := by
      have key0 : ∀ b G D u : ℝ, 0 < b → 0 ≤ D → D + b * u ≤ G → D * u ≤ G ^ 2 / (4 * b) := by
        intro b G D u hb hD hDu
        rw [le_div_iff₀ (by linarith)]
        rcases le_or_gt u 0 with hu | hu
        · have h3 : D * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD hu
          have h4 := mul_nonpos_of_nonpos_of_nonneg h3 hb.le
          nlinarith [sq_nonneg G]
        · have h1 : 0 < D + b * u := by positivity
          have h2 : (D + b * u) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ h1.le hDu 2
          nlinarith [sq_nonneg (D - b * u)]
      obtain ⟨hlt, hom⟩ := hΩ
      have hb0 := hP.b0_pos
      have hb1 := hP.b1_nonneg
      have hb10 := hP.b1_le_b0
      have hmk := hP.market
      have hIG := hP.IG_nonneg
      have hmax : max γP γG = γP := max_eq_left hlt.le
      have hmin : min γP γG = γG := min_eq_right hlt.le
      have hom' : P.b0 * (cr P - dc P) ≤ 2 * P.b0 * γG - P.b1 * γG - P.b0 * γP := by
        have := mul_le_mul_of_nonneg_left hom hb0.le
        have e : P.b0 * ((2 - P.b1 / P.b0) * γG - γP) = 2 * P.b0 * γG - P.b1 * γG - P.b0 * γP := by
          field_simp
        linarith
      unfold dc at hom'
      set c := cr P with hc
      have hcr : c = P.ce - P.IP - P.IG := rfl
      set G := 1 - P.b1 * γG - P.b1 * P.IG - P.b0 * (P.cu + c - γG) with hG
      have hGpos : 0 < G := by nlinarith
      have htau1 : tauStar P γP γG (c - γG) = 1 := by
        unfold tauStar
        rw [hmax, hmin, if_neg (by linarith), if_pos le_rfl]
      have hU1 : Ubar P γP γG (c - γG) = -γG - P.IG := by
        unfold Ubar
        rw [hmax, hmin, if_neg (by linarith), if_pos le_rfl]
        unfold UR; rw [hcr]; ring
      set p0 := (P.b0 * (P.cu + c - γG) - P.b1 * γG - P.b1 * P.IG + 1) / (2 * P.b0) with hp0
      have hp0' : 2 * P.b0 * p0 = P.b0 * (P.cu + c - γG) - P.b1 * γG - P.b1 * P.IG + 1 := by
        rw [hp0]; field_simp
      have hD0 : demand P γP γG p0 (c - γG) = G / 2 := by
        unfold demand; rw [hU1]; linarith
      have hu0 : unitProfit P γP γG p0 (c - γG) = G / (2 * P.b0) := by
        unfold unitProfit; rw [htau1]; field_simp; linarith
      have hpr0 : profit P γP γG p0 (c - γG) = G ^ 2 / (4 * P.b0) := by
        unfold profit; rw [hD0, hu0]; field_simp; ring
      refine ⟨by rw [hD0]; linarith, ⟨⟨p0, c - γG, by rw [hD0]; linarith, rfl⟩, ?_⟩, htau1⟩
      rintro π ⟨p, f, hD, rfl⟩
      rw [hpr0]
      clear_value p0 G c
      subst hc
      unfold profit
      apply key0 _ _ _ _ hb0 hD
      clear hD hpr0 hu0 hD0 hU1 htau1 hp0 hp0' key0
      unfold demand unitProfit Ubar tauStar tauM
      generalize cr P = c at *
      have hce : P.ce = c + P.IP + P.IG := by linarith
      rw [hmax, hmin]
      by_cases h1 : f ≤ c - γP
      · rw [if_pos h1, if_pos h1]
        unfold UN
        have hd : 0 < γP - γG := by linarith
        have := mul_pos hb0 hd
        linarith [hcr, hG]
      rw [if_neg h1, if_neg h1]
      by_cases h2 : c - γG ≤ f
      · rw [if_pos h2, if_pos h2]
        unfold UR
        rw [hce]
        have := mul_nonneg (sub_nonneg.2 hb10) (sub_nonneg.2 h2)
        linarith [hcr, hG]
      rw [if_neg h2, if_neg h2, if_pos hlt, if_pos hlt]
      push Not at h1 h2
      unfold UR
      have hd : 0 < γP - γG := by linarith
      obtain ⟨t, ht⟩ : ∃ t, t = (f - c + γP) / (γP - γG) := ⟨_, rfl⟩
      rw [← ht]
      have hf : f = c - γP + t * (γP - γG) := by rw [ht]; field_simp; ring
      have ht1 : t < 1 := by rw [ht, div_lt_one hd]; linarith
      subst hf
      rw [hce]
      have hs : 0 ≤ 2 * P.b0 * γG - P.b1 * γG - P.b0 * γP - P.b0 * (c - (P.cn - P.cu)) := by linarith
      have e1 := mul_nonneg (sub_nonneg.2 ht1.le) hs
      have e2 := mul_nonneg (mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 ht1.le)) (mul_pos hb0 hd).le
      linarith [hcr, hG]
