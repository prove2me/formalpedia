-- Prove2me | Theorems.hex_25.hex_fb.Thm_PositivityTheory_Sph_below_iff_rows
-- name    : PositivityTheory.Sph.below_iff_rows
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:06:49.852165+00:00
-- url     : https://prove2.me/theorems/25fbc7eb-9177-5efa-afa0-c9ae89c3c012
-- title:
--   Sph: below iff rows
-- statement:
--   The Sph construction uses the below iff rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/BelowIffRows.lean#L56-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/BelowIffRows.lean#L56-L88

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_8e.hex_34.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsVBallSubset
import Definitions.hex_2d.hex_b5.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsIsUnitAddMul
import Definitions.hex_35.hex_69.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LattEq
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k]
variable {n d : ℕ}

theorem PositivityTheory.Sph.below_iff_rows (t : k) (Y Y₀ : Matrix (Fin n) (Fin d) k) : Below t Y Y₀ ↔ ∀ i, Y i ∈ latt t Y₀ := by sorry
