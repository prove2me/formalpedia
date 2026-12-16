-- Prove2me | Theorems.hex_30.hex_d6.Thm_GlobalTheory_PolFan_Mark_abs_le_of_indec
-- name    : GlobalTheory.PolFan.Mark.abs_le_of_indec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:14:33.270285+00:00
-- url     : https://prove2.me/theorems/30d61833-0111-5dae-90f0-9eb0ddc249db
-- title:
--   Mark: abs le of indec
-- statement:
--   The Mark construction uses the abs le of indec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteBilinFormAbsLe.lean#L19-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteBilinFormAbsLe.lean#L19-L50

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark

theorem GlobalTheory.PolFan.Mark.abs_le_of_indec {X : Type} [AddCommGroup X] {m : ℕ} (τ : Fin m → LinearMap.BilinForm ℤ X)
    {x : LinearMap.BilinForm ℤ X} (hx : InRCone τ x)
    (hind : ∀ y z, InRCone τ y → InRCone τ z → y ≠ 0 → z ≠ 0 → y + z ≠ x) (a b : X) :
    |x a b| ≤ ∑ j, |τ j a b| := by sorry
