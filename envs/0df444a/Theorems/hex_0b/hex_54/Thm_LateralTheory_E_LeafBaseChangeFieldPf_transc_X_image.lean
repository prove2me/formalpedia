-- Prove2me | Theorems.hex_0b.hex_54.Thm_LateralTheory_E_LeafBaseChangeFieldPf_transc_X_image
-- name    : LateralTheory.E.LeafBaseChangeFieldPf.transc_X_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:55.128563+00:00
-- url     : https://prove2.me/theorems/0b546817-de69-48e0-b1bc-45d17ab12593
-- title:
--   Leaf Base Change Field Pf: transc X image
-- statement:
--   The Leaf Base Change Field Pf construction uses the transc X image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L40-L46

import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_bf.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafBaseChangeFieldPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open LateralTheory LateralTheory.E LateralTheory.E.LeafBaseChangeFieldPf

theorem LateralTheory.E.LeafBaseChangeFieldPf.transc_X_image {G L : Type} [Field G] [Field L] [Algebra (RatFunc G) L] [Algebra G L]
    [IsScalarTower G (RatFunc G) L] : Transcendental G (algebraMap (RatFunc G) L RatFunc.X) := by sorry
