-- Prove2me | Theorems.hex_15.hex_24.Thm_HighDimSteinerSpanners_thm_2_2a_last_hit_edge_charging
-- name    : HighDimSteinerSpanners.thm_2_2a_last_hit_edge_charging
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:53:29.001111+00:00
-- url     : https://prove2.me/theorems/15240327-8acc-4f1c-9fb1-cde01c20ada7
-- title:
--   High Dim Steiner Spanners: thm 2 2a last hit edge charging
-- statement:
--   The High Dim Steiner Spanners construction uses the thm 2 2a last hit edge charging property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/SteinerSpanners.lean#L92-L105
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/SteinerSpanners.lean#L92-L105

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

theorem HighDimSteinerSpanners.thm_2_2a_last_hit_edge_charging :
    ∀ (C₁ rStar N q K : ℕ), 2 ≤ C₁ → 1 ≤ rStar → 2 ≤ N → 2 ≤ q → 1 ≤ K →
      ∀ (X : Finset (Fin N → Fin q)) (G_hat : SimpleGraph ↥X)
        (L : ↥X → ↥X → Finset ↥X),
        (∀ a b : ↥X, G_hat.Adj a b →
          0 < hammingDist a.val b.val ∧ hammingDist a.val b.val ≤ C₁ * rStar) →
        (∀ x y : ↥X, hammingDist x.val y.val = rStar →
          ∃ q_walk : G_hat.Walk x y,
            q_walk.IsPath ∧ ∀ z ∈ q_walk.support, hammingDist x.val z.val ≤ C₁ * rStar) →
        ListSizeCond C₁ rStar K X L →
        OverlapCond C₁ rStar K X →
        ListHitCond C₁ rStar X L →
        (exactDistPairs X rStar).card ≤ 2 * K ^ 2 * Nat.card G_hat.edgeSet := by sorry
