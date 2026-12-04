-- Prove2me | Theorems.hex_2b.hex_82.Thm_GlobalTheory_FlagBundle_DivPull_unitAt_of_map
-- name    : GlobalTheory.FlagBundle.DivPull.unitAt_of_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:24:44.563863+00:00
-- url     : https://prove2.me/theorems/2b8285e5-0e1c-5215-95d0-2c6b2a453512
-- title:
--   Div Pull: unit At of map
-- statement:
--   The Div Pull construction uses the unit At of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsReducedEffectiveCartierDivisorPullback.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsReducedEffectiveCartierDivisorPullback.lean#L22-L26

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Definitions.hex_7a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedEffectiveCartierDivisorPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.DivPull
variable {F : Type} [Field F] {B Y : GlobalTheory.ProjVar.Var F} {φ : B.Fn →ₐ[F] Y.Fn} {f : Y.X ⟶ B.X}

theorem GlobalTheory.FlagBundle.DivPull.unitAt_of_map (h : (ratOf B).IsHom (ratOf Y) φ f) {y : Y.X} {g : B.Fn} (hg : RegAt (f y) g)
    (hu : UnitAt y (φ g)) : UnitAt (f y) g := by sorry
