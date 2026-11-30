-- Prove2me | Theorems.hex_41.hex_86.Thm_LateralTheory_DivDb_ProjPf_root_minpoly
-- name    : LateralTheory.DivDb.ProjPf.root_minpoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:37.497142+00:00
-- url     : https://prove2.me/theorems/4186f125-91fd-55aa-8115-05741cef9154
-- title:
--   Proj Pf: root minpoly
-- statement:
--   The Proj Pf construction uses the root minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L8-L13

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_53.hex_51.Def_Development_EtaleCohomology_DivisorCycles_ProjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ProjPf
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.ProjPf.root_minpoly (X : LateralTheory.DivDb.Mat C N) (c : C) (h : X.charpoly.IsRoot c) :
    (minpoly C X).IsRoot c := by sorry
