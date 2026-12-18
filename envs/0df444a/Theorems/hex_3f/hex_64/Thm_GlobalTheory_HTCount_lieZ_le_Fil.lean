-- Prove2me | Theorems.hex_3f.hex_64.Thm_GlobalTheory_HTCount_lieZ_le_Fil
-- name    : GlobalTheory.HTCount.lieZ_le_Fil
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:42:43.194636+00:00
-- url     : https://prove2.me/theorems/3f64b14e-e037-5a89-af68-0f2ce37dfe2a
-- title:
--   HTCount: lie Z le Fil
-- statement:
--   The HTCount construction uses the lie Z le Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceLeHodgeFiltration.lean#L26-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceLeHodgeFiltration.lean#L26-L69

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
import Definitions.hex_8e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionHodgeSubspaceLeHodgeFiltration
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTCount

theorem GlobalTheory.HTCount.lieZ_le_Fil : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R]
    (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ) (k : Type) [Field k] (β : R →+* k) (s : Sp k ⟶ Sp R), s = spMap β →
    ∀ o₀ : GlobalTheory.UPel.HT.Obj b N s, GlobalTheory.HTCount.lieZ o₀ β ≤ Fil o₀.A := by sorry
