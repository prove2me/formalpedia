-- Prove2me | solution 1 for RecGaussColoring.Main.LD.VV_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:38.071042+00:00
-- url     : https://prove2.me/submissions/6b905eb9-a1da-4f03-a129-d27cc1de3795

import Definitions.hex_30.hex_00.Def_RecGaussColoring_Main_LD_Params

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.LD
open RecGaussColoring.Main Cohen2019.Robust

lemma uu_pos {U σ : ℝ} (hσ : 0 < σ) : 0 < uu U σ := Real.sqrt_pos.2 (by positivity)
lemma uu_sq {U σ : ℝ} (hσ : 0 < σ) : (uu U σ)^2 = U^2 + σ := Real.sq_sqrt (by positivity)

lemma vs_pos {ξ u : ℝ} (hξ : ξ ≤ 1) (hu : 0 < u) : 0 < vs ξ u := by
  unfold vs; apply div_pos _ hu
  have : (1:ℝ) < Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma sqrt3_sub_sq_le {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) : (Real.sqrt 3 - ξ)^2 ≤ 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : (1:ℝ) ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

/-- `G ≥ 3(1+c)σ/ū²`. -/
lemma GG_lower {c ξ U σ : ℝ} (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ)
    (hU : 1/(1+c) ≤ U^2) :
    3*(1+c)*σ / (uu U σ)^2 ≤ GG c ξ (uu U σ) := by
  have hu := uu_pos (U := U) hσ
  have hu2 := uu_sq (U := U) hσ
  unfold GG RR vs
  rw [div_pow]
  have h3 := sqrt3_sub_sq_le hξ0 hξ1
  have hu2p : 0 < (uu U σ)^2 := by positivity
  have hcu : 1 ≤ (1+c) * U^2 := by
    rw [div_le_iff₀ (by linarith)] at hU; linarith
  rw [div_le_iff₀ hu2p]
  have : (Real.sqrt 3 - ξ)^2 / (uu U σ)^2 * (uu U σ)^2 = (Real.sqrt 3 - ξ)^2 := by
    field_simp
  rw [sub_mul, this, hu2]
  nlinarith


lemma tau_sub_vs {c ξ u : ℝ} (hv : 0 < vs ξ u) : tau c ξ u - vs ξ u = GG c ξ u / vs ξ u := by
  unfold tau GG; field_simp

lemma K0_sq_identity {c ξ u ε : ℝ} (hv : 0 < vs ξ u)
    (harg : 0 ≤ 2 * RR c ξ * GG c ξ u / (vs ξ u)^2 - ε) :
    (K0 c ξ u ε)^2 = (tau c ξ u)^2 - 2 * RR c ξ - ε := by
  unfold K0; rw [Real.sq_sqrt harg]; unfold tau GG; field_simp

lemma c1_pos {c B : ℝ} (hc : 0 < c) : 0 < c1 c B := by unfold c1; positivity

lemma P_lower {c ξ U σ B : ℝ} (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hUB : |U| ≤ B) (hU : 1/(1+c) ≤ U^2) :
    c1 c B * σ ≤ 2 * RR c ξ * GG c ξ (uu U σ) := by
  have hG := GG_lower (U := U) hc hξ0 hξ1 hσ hU
  have hu2 := uu_sq (U := U) hσ
  have hu2le : (uu U σ)^2 ≤ B^2 + 1 := by
    rw [hu2]; have : U^2 ≤ B^2 := by
      have := sq_abs U; nlinarith [abs_nonneg U]
    linarith
  have h1 : 3*(1+c)*σ / (B^2+1) ≤ 3*(1+c)*σ / (uu U σ)^2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos (uu_pos hσ) 2) hu2le
  have hR : 3 ≤ 2 * RR c ξ := by unfold RR; linarith
  have hGp : 0 ≤ GG c ξ (uu U σ) := le_trans (by positivity) hG
  unfold c1
  calc 9*(1+c)/(B^2+1) * σ = 3 * (3*(1+c)*σ / (B^2+1)) := by ring
    _ ≤ 3 * GG c ξ (uu U σ) := by linarith
    _ ≤ 2 * RR c ξ * GG c ξ (uu U σ) := by nlinarith

lemma vs_sq_le {c ξ U σ : ℝ} (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ)
    (hU : 1/(1+c) ≤ U^2) : (vs ξ (uu U σ))^2 ≤ 3*(1+c) := by
  have hu2 := uu_sq (U := U) hσ
  have hu : 0 < uu U σ := uu_pos hσ
  unfold vs; rw [div_pow, div_le_iff₀ (by positivity), hu2]
  have h3 := sqrt3_sub_sq_le hξ0 hξ1
  have hcu : 1 ≤ (1+c) * U^2 := by
    rw [div_le_iff₀ (by linarith)] at hU; linarith
  nlinarith

end RecGaussColoring.Main.LD

open RecGaussColoring.Main RecGaussColoring.Main.LD Cohen2019.Robust

set_option maxHeartbeats 1000000 in
/-- The explicit choice `V` satisfies the requirement `hV` of `inner_tail`. -/
theorem solution {c ξ σ ε U B D : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hξ : ξ = σ^4) (hε0 : 0 ≤ ε) (hUB : |U| ≤ B) (hU : 1/(1+c) ≤ U^2) (hD : 0 ≤ D)
    (hω : om c B σ ε ≤ 1/2) :
    (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (GG c ξ (uu U σ) / vs ξ (uu U σ)) ≤
      VV c B σ ξ ε D (U^2 - 1/(1+c)) / uu U σ *
        (K0 c ξ (uu U σ) ε - Real.sqrt (2*ξ)) := by
  have hξ0 : 0 ≤ ξ := by rw [hξ]; positivity
  have hξ1 : ξ ≤ 1 := by rw [hξ]; exact pow_le_one₀ hσ0.le hσ1
  set u := uu U σ with hudef
  have hu : 0 < u := uu_pos hσ0
  have hu2 : u^2 = U^2 + σ := uu_sq hσ0
  set ς := vs ξ u with hςdef
  have hς : 0 < ς := vs_pos hξ1 hu
  have hςu : ς * u = Real.sqrt 3 - ξ := by rw [hςdef]; unfold vs; field_simp
  have hς2 : ς^2 ≤ 3*(1+c) := vs_sq_le hc hξ0 hξ1 hσ0 hU
  set G := GG c ξ u with hGdef
  have hG : 0 < G := lt_of_lt_of_le (by positivity) (GG_lower hc hξ0 hξ1 hσ0 hU)
  set R := RR c ξ with hRdef
  set P := 2 * R * G with hPdef
  have hP : c1 c B * σ ≤ P := P_lower hc hξ0 hξ1 hσ0 hσ1 hUB hU
  have hc1 := c1_pos (B := B) hc
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hP
  set W := U^2 - 1/(1+c) with hWdef
  have hW : 0 ≤ W := by rw [hWdef]; linarith
  set ω₁ := ε * (3*(1+c)) / (c1 c B * σ)
  set ω₂ := Real.sqrt (6*(1+c)/c1 c B) * σ
  have hω1 : 0 ≤ ω₁ := by positivity
  have hω2 : 0 ≤ ω₂ := by positivity
  have homeq : om c B σ ε = ω₁ + ω₂ := rfl
  rw [homeq] at hω
  -- K0 * ς = √(P - ε ς²)
  have hK0ς : K0 c ξ u ε * ς = Real.sqrt (P - ε * ς^2) := by
    have e1 : K0 c ξ u ε * ς = Real.sqrt ((2 * R * G / ς^2 - ε) * ς^2) := by
      unfold K0; rw [Real.sqrt_mul' _ (sq_nonneg ς), Real.sqrt_sq hς.le]
    rw [e1]; congr 1; rw [hPdef]; field_simp
  -- Step A
  have hy : ε * ς^2 ≤ ω₁ * P := by
    have h1 : ε * ς^2 ≤ ε * (3*(1+c)) := mul_le_mul_of_nonneg_left hς2 hε0
    have h2 : ε * (3*(1+c)) = ω₁ * (c1 c B * σ) :=
      (div_mul_cancel₀ _ (ne_of_gt (by positivity))).symm
    have h3 : ω₁ * (c1 c B * σ) ≤ ω₁ * P := mul_le_mul_of_nonneg_left hP hω1
    linarith
  have hA1 : Real.sqrt P * (1 - ω₁) ≤ Real.sqrt (P - ε * ς^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hPpos.le]
    have : (1 - ω₁)^2 ≤ 1 - ω₁ := by nlinarith
    nlinarith
  have hA2 : Real.sqrt (2*ξ) * ς ≤ Real.sqrt P * ω₂ := by
    rw [← Real.sqrt_sq hς.le, ← Real.sqrt_mul (by positivity)]
    have hω2' : ω₂ = Real.sqrt ((6*(1+c)/c1 c B) * σ^2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ0.le]
    rw [hω2', ← Real.sqrt_mul hPpos.le]
    apply Real.sqrt_le_sqrt
    have e1 : P * (6*(1+c)/c1 c B * σ^2) ≥ c1 c B * σ * (6*(1+c)/c1 c B * σ^2) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    have e2 : c1 c B * σ * (6*(1+c)/c1 c B * σ^2) = 6*(1+c)*σ^3 := by
      field_simp
    have e3 : 2*ξ*ς^2 ≤ 2*ξ*(3*(1+c)) := mul_le_mul_of_nonneg_left hς2 (by positivity)
    have e4 : σ^4 ≤ σ^3 := pow_le_pow_of_le_one hσ0.le hσ1 (by norm_num)
    rw [hξ] at e3
    nlinarith
  have hA : Real.sqrt P * (1 - (ω₁ + ω₂)) ≤ Real.sqrt (P - ε * ς^2) - Real.sqrt (2*ξ) * ς := by
    nlinarith
  -- Step B
  have hB' : G * u ≤ Real.sqrt P * (Real.sqrt W + bb c σ ξ) := by
    have hb0 : 0 ≤ bb c σ ξ := Real.sqrt_nonneg _
    have hb2 : (bb c σ ξ)^2 = σ + (6+4*c)*ξ := Real.sq_sqrt (by positivity)
    have hsW : (Real.sqrt W)^2 = W := Real.sq_sqrt hW
    rw [← Real.sqrt_sq (by positivity : 0 ≤ G * u),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt W + bb c σ ξ), ← Real.sqrt_mul hPpos.le]
    apply Real.sqrt_le_sqrt
    -- G² u² ≤ 2RG (√W+b)²
    have hsq : W + (bb c σ ξ)^2 ≤ (Real.sqrt W + bb c σ ξ)^2 := by
      nlinarith [Real.sqrt_nonneg W]
    have hGu : G * u^2 ≤ 2 * R * (W + (bb c σ ξ)^2) := by
      have hςu2 : ς^2 * u^2 = (Real.sqrt 3 - ξ)^2 := by rw [← mul_pow, hςu]
      have hGexp : G * u^2 = 2 * R * u^2 - (Real.sqrt 3 - ξ)^2 := by
        rw [hGdef]; unfold GG; rw [← hRdef, ← hςdef, sub_mul, hςu2]
      rw [hGexp, hb2, hu2, hWdef]
      have h2R : 2 * R = 3*(1+c) + 2*ξ := by rw [hRdef]; unfold RR; ring
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3 : Real.sqrt 3 ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hc1' : 2 * R * (1 / (1 + c)) = 3 + 2*ξ/(1+c) := by
        rw [h2R]; field_simp
      have h2ξ : 2*ξ/(1+c) ≤ 2*ξ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hsq3 : 3 - 4*ξ ≤ (Real.sqrt 3 - ξ)^2 := by nlinarith
      have h18 : 18*ξ ≤ 2 * R * ((6+4*c)*ξ) := by
        rw [h2R]
        have e : (3*(1+c) + 2*ξ) * ((6+4*c)*ξ) = 18*ξ + (30*c*ξ + 12*c*c*ξ + 12*ξ*ξ + 8*c*ξ*ξ) := by
          ring
        rw [e]
        have : 0 ≤ 30*c*ξ + 12*c*c*ξ + 12*ξ*ξ + 8*c*ξ*ξ := by positivity
        linarith
      have e : 2 * R * (U^2 + σ) - (Real.sqrt 3 - ξ)^2 - 2 * R * (U^2 - 1/(1+c) + (σ + (6+4*c)*ξ))
          = 2 * R * (1 / (1 + c)) - 2 * R * ((6+4*c)*ξ) - (Real.sqrt 3 - ξ)^2 := by ring
      linarith
    calc (G * u)^2 = G * (G * u^2) := by ring
      _ ≤ G * (2 * R * (W + (bb c σ ξ)^2)) := mul_le_mul_of_nonneg_left hGu hG.le
      _ ≤ G * (2 * R * (Real.sqrt W + bb c σ ξ)^2) := by
          have hR : 0 ≤ R := by rw [hRdef]; unfold RR; positivity
          gcongr
      _ = P * (Real.sqrt W + bb c σ ξ)^2 := by rw [hPdef]; ring
  -- Step C
  have hC : Real.sqrt (D+σ) + Real.sqrt (2*ξ) ≤ Real.sqrt D + aa σ ξ := by
    unfold aa
    have : Real.sqrt (D+σ) ≤ Real.sqrt D + Real.sqrt σ := by
      apply Real.sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hD, Real.sq_sqrt hσ0.le, Real.sqrt_nonneg D, Real.sqrt_nonneg σ]
    linarith
  have hω' : 0 < 1 - (ω₁ + ω₂) := by linarith
  have ha0 : 0 ≤ Real.sqrt D + aa σ ξ := by unfold aa; positivity
  have hb0 : 0 ≤ Real.sqrt W + bb c σ ξ := by unfold bb; positivity
  -- final: multiply out
  have hfin : (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (G * u) ≤
      VV c B σ ξ ε D W * (Real.sqrt (P - ε * ς^2) - Real.sqrt (2*ξ) * ς) := by
    have hVeq : VV c B σ ξ ε D W * (1 - (ω₁ + ω₂)) =
        (Real.sqrt D + aa σ ξ) * (Real.sqrt W + bb c σ ξ) := by
      unfold VV; rw [homeq]; field_simp
    have hV0 : 0 ≤ VV c B σ ξ ε D W := by
      unfold VV; rw [homeq]; positivity
    calc (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (G * u)
        ≤ (Real.sqrt D + aa σ ξ) * (Real.sqrt P * (Real.sqrt W + bb c σ ξ)) := by
          apply mul_le_mul hC hB' (by positivity) ha0
      _ = VV c B σ ξ ε D W * (Real.sqrt P * (1 - (ω₁ + ω₂))) := by
          rw [show VV c B σ ξ ε D W * (Real.sqrt P * (1 - (ω₁ + ω₂))) =
            (VV c B σ ξ ε D W * (1 - (ω₁ + ω₂))) * Real.sqrt P by ring, hVeq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA hV0
  -- divide by ς u
  have hsu : 0 < ς * u := by positivity
  rw [← mul_le_mul_iff_of_pos_right hsu]
  have lhs : (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (G / ς) * (ς * u) =
      (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (G * u) := by field_simp
  have rhs : VV c B σ ξ ε D W / u * (K0 c ξ u ε - Real.sqrt (2*ξ)) * (ς * u) =
      VV c B σ ξ ε D W * (K0 c ξ u ε * ς - Real.sqrt (2*ξ) * ς) := by field_simp
  rw [lhs, rhs, hK0ς]
  exact hfin
