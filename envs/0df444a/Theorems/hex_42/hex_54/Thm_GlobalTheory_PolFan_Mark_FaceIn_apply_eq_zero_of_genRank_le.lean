-- Prove2me | Theorems.hex_42.hex_54.Thm_GlobalTheory_PolFan_Mark_FaceIn_apply_eq_zero_of_genRank_le
-- name    : GlobalTheory.PolFan.Mark.FaceIn.apply_eq_zero_of_genRank_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:30:52.27983+00:00
-- url     : https://prove2.me/theorems/42543a4c-c199-5d32-869f-bdc7017813d4
-- title:
--   Face In: apply eq zero of gen Rank le
-- statement:
--   The Face In construction uses the apply eq zero of gen Rank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InRealConeCellOfInFaceOfCellFormCMField.lean#L45-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InRealConeCellOfInFaceOfCellFormCMField.lean#L45-L64

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_c2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.PolFan.Mark.FaceIn
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolFan.Mark.FaceIn.apply_eq_zero_of_genRank_le {m m' : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} {s : Fin m' → Fin m}
    {h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ} (h0 : ∀ j, h (γ (s j)) = 0) (hr : genRank γ ≤ genRank fun j => γ (s j))
    (j : Fin m) : h (γ j) = 0 := by sorry
