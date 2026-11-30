-- Prove2me | Theorems.hex_33.hex_75.Thm_LateralTheory_DivDb_TorusPtPf_TorusPt_of
-- name    : LateralTheory.DivDb.TorusPtPf.TorusPt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:47:27.48746+00:00
-- url     : https://prove2.me/theorems/3375a474-1e65-572f-9153-7892569605b4
-- title:
--   Torus Pt Pf: Torus Pt of
-- statement:
--   The Torus Pt Pf construction uses the Torus Pt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TorusPtPf.lean#L66-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TorusPtPf.lean#L66-L109

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TorusPtPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C]

theorem LateralTheory.DivDb.TorusPtPf.TorusPt_of (hE : ExpVan) (hS : SpecPt) : TorusPt := by sorry
