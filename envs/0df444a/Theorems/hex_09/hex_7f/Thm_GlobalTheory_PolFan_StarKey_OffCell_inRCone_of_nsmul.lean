-- Prove2me | Theorems.hex_09.hex_7f.Thm_GlobalTheory_PolFan_StarKey_OffCell_inRCone_of_nsmul
-- name    : GlobalTheory.PolFan.StarKey.OffCell.inRCone_of_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:33:59.873857+00:00
-- url     : https://prove2.me/theorems/097fe6d8-c5e9-5eba-a098-841dead20241
-- title:
--   Off Cell: in RCone of nsmul
-- statement:
--   The Off Cell construction uses the in RCone of nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionEstimateOffCentreCell.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionEstimateOffCentreCell.lean#L36-L46

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_9b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeOnCentreCellStatement
import Definitions.hex_1c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionEstimateOffCentreCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarKey GlobalTheory.PolFan.StarKey.OffCell

theorem GlobalTheory.PolFan.StarKey.OffCell.inRCone_of_nsmul {X : Type} [AddCommGroup X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    {β : LinearMap.BilinForm ℤ X} {k : ℕ} {c : Fin m → ℕ} (hk : 0 < k) (e : k • β = ∑ i, c i • γ i) : InRCone γ β := by sorry
