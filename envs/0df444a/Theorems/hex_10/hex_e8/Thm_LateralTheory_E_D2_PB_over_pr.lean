-- Prove2me | Theorems.hex_10.hex_e8.Thm_LateralTheory_E_D2_PB_over_pr
-- name    : LateralTheory.E.D2.PB.over_pr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:01.294578+00:00
-- url     : https://prove2.me/theorems/10e8352c-82f4-55f1-8e68-502461ba087d
-- title:
--   PB: over pr
-- statement:
--   The PB construction uses the over pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatPf.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatPf.lean#L15-L17

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_94.hex_37.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2

theorem LateralTheory.E.D2.PB.over_pr {E E' : Spc} (f : E ⟶ E') {N : ℕ} (V : E' ⟶ ofCat (glCat N)) :
    PB.over f V ≫ PB.pr V = PB.pr (f ≫ V) ≫ f := by sorry
