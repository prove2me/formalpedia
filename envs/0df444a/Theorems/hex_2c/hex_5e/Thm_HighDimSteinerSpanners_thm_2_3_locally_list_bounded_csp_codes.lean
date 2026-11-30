-- Prove2me | Theorems.hex_2c.hex_5e.Thm_HighDimSteinerSpanners_thm_2_3_locally_list_bounded_csp_codes
-- name    : HighDimSteinerSpanners.thm_2_3_locally_list_bounded_csp_codes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:53:21.883023+00:00
-- url     : https://prove2.me/theorems/2c5e0a1f-a40b-4571-b875-22faa300edee
-- title:
--   High Dim Steiner Spanners: thm 2 3 locally list bounded csp codes
-- statement:
--   The High Dim Steiner Spanners construction uses the thm 2 3 locally list bounded csp codes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/SteinerSpanners.lean#L154-L172
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/SteinerSpanners.lean#L154-L172

module
public import Definitions.hex_3d.hex_0f.Def_LeanPool_SteinerSpanners_Defs
public import Definitions.hex_53.hex_2f.Def_LeanPool_SteinerSpanners_Glue
public import Definitions.hex_b2.hex_3d.Def_LeanPool_SteinerSpanners_Projection
public import Definitions.hex_78.hex_09.Def_LeanPool_SteinerSpanners_Combinatorics
public import Definitions.hex_eb.hex_35.Def_LeanPool_SteinerSpanners_CSP
public import Definitions.hex_78.hex_cb.Def_LeanPool_SteinerSpanners_Bucketing
public import Definitions.hex_5d.hex_e8.Def_LeanPool_SteinerSpanners_Hamming
public import Definitions.hex_45.hex_d5.Def_LeanPool_SteinerSpanners_Dvoretzky
public import Definitions.hex_85.hex_b7.Def_LeanPool_SteinerSpanners
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open HighDimSteinerSpanners
open HighDimSteinerSpanners

theorem HighDimSteinerSpanners.thm_2_3_locally_list_bounded_csp_codes :
    ∃ M_L : ℝ, 0 < M_L ∧
      ∀ C₁ : ℕ, 3 ≤ C₁ →
        ∃ (L q K R₀ : ℕ) (μ₀ : ℝ),
          2 ≤ L ∧ (L : ℝ) ≤ M_L * (C₁ : ℝ) ^ 3 * Real.logb 2 (C₁ : ℝ) ∧
          2 ≤ q ∧ K = 20 * C₁ ^ 2 ∧ 160 * C₁ < R₀ ∧ 0 < μ₀ ∧
          let c : ℝ := (2 : ℝ) ^ (-((2 * L + 5 : ℕ) : ℝ))
          ∀ rStar : ℕ, R₀ ≤ rStar →
            let N : ℕ := 2 ^ L * rStar
            ∃ (X : Finset (Fin N → Fin q)) (L_X : ↥X → ↥X → Finset ↥X),
              2 ≤ X.card ∧
              (2 : ℝ) / 5 * μ₀ * (rStar : ℝ) ≤ Real.logb 2 (X.card : ℝ) ∧
              Real.logb 2 (X.card : ℝ) ≤ (3 : ℝ) / 2 * μ₀ * (rStar : ℝ) ∧
              (1 : ℝ) / 192 * (X.card : ℝ) ^ (1 + c) ≤ ((exactDistPairs X rStar).card : ℝ) ∧
              (∀ x ∈ X, ∀ y ∈ X, x ≠ y → (rStar : ℝ) / 2 ≤ (hammingDist x y : ℝ)) ∧
              ListSizeCond C₁ rStar K X L_X ∧
              OverlapCond C₁ rStar K X ∧
              ListHitCond C₁ rStar X L_X := by sorry
