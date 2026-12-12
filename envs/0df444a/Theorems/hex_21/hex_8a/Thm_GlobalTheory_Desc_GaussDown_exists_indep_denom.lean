-- Prove2me | Theorems.hex_21.hex_8a.Thm_GlobalTheory_Desc_GaussDown_exists_indep_denom
-- name    : GlobalTheory.Desc.GaussDown.exists_indep_denom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:04:37.054119+00:00
-- url     : https://prove2.me/theorems/218a9c58-3420-5506-afd0-90c20e7c2f73
-- title:
--   Gauss Down: exists indep denom
-- statement:
--   The Gauss Down construction uses the exists indep denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIndepDenom.lean#L77-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIndepDenom.lean#L77-L117

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIndepDenom
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussDown

theorem GlobalTheory.Desc.GaussDown.exists_indep_denom {R₁ F₁ : Type} [CommRing R₁] [IsDomain R₁] [Field F₁] (c₁ : R₁ →+* F₁) {n : ℕ}
    (y : Fin n → F₁) :
    ∃ (m : ℕ) (b : Fin m → F₁) (δ : R₁) (G : Fin n → Fin m → R₁),
      (∀ r : Fin m → R₁, ∑ i, c₁ (r i) * b i = 0 → r = 0) ∧ δ ≠ 0 ∧
        ∀ l, c₁ δ * y l = ∑ i, c₁ (G l i) * b i := by sorry
