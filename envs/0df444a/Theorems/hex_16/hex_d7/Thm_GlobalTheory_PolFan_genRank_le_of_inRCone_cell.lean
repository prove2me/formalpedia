-- Prove2me | Theorems.hex_16.hex_d7.Thm_GlobalTheory_PolFan_genRank_le_of_inRCone_cell
-- name    : GlobalTheory.PolFan.genRank_le_of_inRCone_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:15:44.685928+00:00
-- url     : https://prove2.me/theorems/16d74cea-26d9-5320-88bf-8de226ea2321
-- title:
--   Pol Fan: gen Rank le of in RCone cell
-- statement:
--   The Pol Fan construction uses the gen Rank le of in RCone cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRankLeOfInRealConePolyhedralCell.lean#L8-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRankLeOfInRealConePolyhedralCell.lean#L8-L52

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_52.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRankLeOfInRealConePolyhedralCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.genRank_le_of_inRCone_cell : ∀ (O : Type) [CommRing O] (bar : O → O) (ψ : InvFun O) (X : Type) [AddCommGroup X]
    [Module O X] [Module.Finite O X] (m n : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (v : Fin n → LinearMap.BilinForm ℤ X),
    IsCell bar ψ γ → (∀ j, v j ∈ balForms bar X) → (∀ j y, 0 ≤ v j y y) → (∀ j, InRCone γ (v j)) →
    genRank v ≤ genRank γ := by sorry
