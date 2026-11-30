-- Prove2me | Theorems.hex_22.hex_24.Thm_LateralTheory_E_InjectiveSections_eval_injective
-- name    : LateralTheory.E.InjectiveSections.eval_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:49:28.16056+00:00
-- url     : https://prove2.me/theorems/2224c8aa-ed84-5417-9023-c1c3b8dfeb8d
-- title:
--   Injective Sections: eval injective
-- statement:
--   The Injective Sections construction uses the eval injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInjSecInjOf.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInjSecInjOf.lean#L28-L33

import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
import Definitions.hex_62.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafInjSecInjOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.InjectiveSections

theorem LateralTheory.E.InjectiveSections.eval_injective (q : ℕ) (M : Shv (ZMod q)) [Injective M] (U : Scheme.{0}) :
    Injective (M.obj.obj (op U)) := by sorry
