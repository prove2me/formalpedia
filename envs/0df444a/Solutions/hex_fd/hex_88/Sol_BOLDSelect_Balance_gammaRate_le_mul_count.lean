-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_le_mul_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:35:35.663215+00:00
-- url     : https://prove2.me/submissions/ed35f735-e22b-4e97-a080-a8addd0ed25f

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_42.hex_22.Thm_BOLDSelect_Balance_root_near_of_ratio
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

/-- the root of (10) at a state whose parameters lie in the parameter spaces -/
private lemma root_spec_of_mem {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) ∧
      (N x : ℝ) * rateD Fam x (root Fam N θ x y) (θ x) +
        (N y : ℝ) * rateD Fam y (root Fam N θ x y) (θ y) = 0 := by
  obtain ⟨hix, hmx⟩ := hΘ.2.1 x _ hx
  obtain ⟨hiy, hmy⟩ := hΘ.2.1 y _ hy
  exact root_spec Fam N θ x y (hFam _ _) hix hmx (hFam _ _) hiy hmy
    (fun u hu => hΘ.2.2 x y _ hx _ hy u hu)
    (fun u hu => hΘ.2.2 y x _ hy _ hx u (by rwa [uIcc_comm]))

/-- `rateE` from a strict upper bound in `EReal` -/
private lemma rateE_le_ofReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ c : ℝ)
    (hc : 0 ≤ c) (h : rateI Fam x u θ ≤ (c : EReal)) : rateE Fam x u θ ≤ ENNReal.ofReal c := by
  unfold rateE
  calc (rateI Fam x u θ).toENNReal ≤ ((c : ℝ) : EReal).toENNReal := EReal.toENNReal_le_toENNReal h
    _ = ENNReal.ofReal c := by
      rw [show ((c : ℝ) : EReal) = ((ENNReal.ofReal c : ℝ≥0∞) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hc], EReal.toENNReal_coe]

/-- `rateE` from a lower bound in `EReal` -/
private lemma ofReal_le_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ c : ℝ)
    (h : (c : EReal) ≤ rateI Fam x u θ) : ENNReal.ofReal c ≤ rateE Fam x u θ := by
  unfold rateE
  by_cases hc : c ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hc]; exact zero_le
  push Not at hc
  calc ENNReal.ofReal c = ((c : ℝ) : EReal).toENNReal := by
        rw [show ((c : ℝ) : EReal) = ((ENNReal.ofReal c : ℝ≥0∞) : EReal) by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hc.le], EReal.toENNReal_coe]
    _ ≤ (rateI Fam x u θ).toENNReal := EReal.toENNReal_le_toENNReal h

/-- both sample means eventually sit in small boxes around the true means, inside `H` -/
private lemma eventually_near {M : ℕ} (a b : Fin M → ℝ) (μ : Fin M → ℝ) (θ : ℕ → Fin M → ℝ) (x : Fin M)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x))) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ n in atTop, θ n x ∈ Icc (a x) (b x) ∧ |θ n x - μ x| < ε := by
  have h1 : ∀ᶠ n in atTop, θ n x ∈ Icc (a x) (b x) := hθx (Icc_mem_nhds hμx.1 hμx.2)
  have h2 : ∀ᶠ n in atTop, |θ n x - μ x| < ε := by
    have := (Metric.tendsto_nhds.1 hθx) ε hε
    filter_upwards [this] with n hn; rwa [Real.dist_eq] at hn
  exact h1.and h2

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθΘ : ∀ n z, θ n z ∈ Θ z)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      gammaRate Fam (N n) (θ n) x y ≤ (N n y : ℝ≥0∞) * ENNReal.ofReal C := by
  have hμxΘ : μ x ∈ Θ x := (hΘ.1 x).2.2.1 (Ioo_subset_Icc_self hμx)
  have hμyΘ : μ y ∈ Θ y := (hΘ.1 y).2.2.1 (Ioo_subset_Icc_self hμy)
  have hdom : (μ x, μ y) ∈ effDom Fam y := hΘ.2.2 y x (μ y) hμyΘ (μ x) hμxΘ (μ x) right_mem_uIcc
  have hcont := ((hA2 y).1 (μ y) (Ioo_subset_Icc_self hμy) (μ x) hdom).1
  set I0 := rateI Fam y (μ x) (μ y)
  have hI0top : I0 ≠ ⊤ := interior_subset hdom
  have hI0nn : 0 ≤ I0 := rateI_nonneg Fam y (μ x) (μ y) (hFam _ _)
  have hI0 : I0 = ((I0.toReal : ℝ) : EReal) := (EReal.coe_toReal hI0top (by
    intro h; rw [h] at hI0nn; exact absurd hI0nn (by simp))).symm
  set C := I0.toReal + 1
  have hC : 0 ≤ C := by have := EReal.toReal_nonneg hI0nn; simp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  have hlim := hcont.tendsto.comp (hθx.prodMk_nhds hθy)
  have hlt : I0 < ((C : ℝ) : EReal) := by
    rw [hI0]; exact EReal.coe_lt_coe_iff.2 (by simp only [C]; linarith)
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  simp only [Function.comp_apply] at hn
  obtain ⟨hix, hmx⟩ := hΘ.2.1 x _ (hθΘ n x)
  obtain ⟨hiy, hmy⟩ := hΘ.2.1 y _ (hθΘ n y)
  have hle := gammaRate_le_of_mem_uIcc Fam (N n) (θ n) x y (hFam _ _) hix hmx (hFam _ _) hiy hmy
    (fun u hu => hΘ.2.2 x y _ (hθΘ n x) _ (hθΘ n y) u hu)
    (fun u hu => hΘ.2.2 y x _ (hθΘ n y) _ (hθΘ n x) u (by rwa [uIcc_comm])) (θ n x)
    left_mem_uIcc
  have h0 : rateE Fam x (θ n x) (θ n x) = 0 := by
    unfold rateE; rw [rateI_self_eq_zero Fam x _ (hFam _ _) hix hmx]; simp
  rw [h0, mul_zero, zero_add] at hle
  exact hle.trans (by gcongr; exact rateE_le_ofReal Fam y _ _ C hC hn.le)

