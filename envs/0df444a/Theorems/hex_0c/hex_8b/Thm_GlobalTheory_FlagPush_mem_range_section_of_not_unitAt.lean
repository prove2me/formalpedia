-- Prove2me | Theorems.hex_0c.hex_8b.Thm_GlobalTheory_FlagPush_mem_range_section_of_not_unitAt
-- name    : GlobalTheory.FlagPush.mem_range_section_of_not_unitAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:06:05.847031+00:00
-- url     : https://prove2.me/theorems/0c8bbd43-54b3-5173-9c3b-b97e3f76ac2e
-- title:
--   Flag Push: mem range section of not unit At
-- statement:
--   The Flag Push construction uses the mem range section of not unit At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeDiagonalOfNotUnitTransitionEntry.lean#L13-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeDiagonalOfNotUnitTransitionEntry.lean#L13-L86

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_34.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsCompEqOfFunctionFieldMapsAgreeStatement
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvalRegularFunctionsAtFieldPointStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeDiagonalOfNotUnitTransitionEntry
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
open GlobalTheory GlobalTheory.FlagPush

theorem GlobalTheory.FlagPush.mem_range_section_of_not_unitAt : ∀ (F : Type) [Field F] (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), Refines E E' φ f → ∀ W : Dbl Y, (∀ u : X.Fn, W.α₁ (φ u) = W.α₂ (φ u)) → ∀ (τ : ι) (a b : Fin (m τ)) (z : W.Z), ∀ A₁ ∈ E'.S (W.p₁ z), ∀ A₂ ∈ E'.S (W.p₂ z), AlmostLow τ a b (A₁.map W.α₁ * (A₂.map W.α₂)⁻¹) → ¬ UnitAt z ((A₁.map W.α₁ * (A₂.map W.α₂)⁻¹) τ a b) → z ∈ Set.range W.δ := by sorry
