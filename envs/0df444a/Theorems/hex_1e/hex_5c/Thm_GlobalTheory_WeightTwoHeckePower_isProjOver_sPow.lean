-- Prove2me | Theorems.hex_1e.hex_5c.Thm_GlobalTheory_WeightTwoHeckePower_isProjOver_sPow
-- name    : GlobalTheory.WeightTwoHeckePower.isProjOver_sPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:22:15.622868+00:00
-- url     : https://prove2.me/theorems/1e5c254e-abed-5a88-8c05-2cff5e34d515
-- title:
--   Weight Two Hecke Power: is Proj Over s Pow
-- statement:
--   The Weight Two Hecke Power construction uses the is Proj Over s Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsProjOverSPow.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsProjOverSPow.lean#L10-L15

import Mathlib
import Definitions.hex_a8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckePowOne
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoordValuationBoundLocal
import Definitions.hex_03.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowerOfAbelianSchemeProjective
import Definitions.hex_0b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsProjOverSPow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.WeightTwoHeckePower
open GlobalTheory GlobalTheory.WeightTwoHeckePower

theorem GlobalTheory.WeightTwoHeckePower.isProjOver_sPow : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.CompactB → ∀ (gb : GBase D.toG ℂ) (N : ℕ), 3 ≤ N →
    N.Coprime p → ∀ (X : GenModel gb N) (r : ℕ), IsProjOver (sPow X r) := by sorry
