-- Prove2me | Theorems.hex_44.hex_37.Thm_LateralTheory_E_KillCokPf_Glue_ProdGlue_of
-- name    : LateralTheory.E.KillCokPf.Glue.ProdGlue_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:06.306246+00:00
-- url     : https://prove2.me/theorems/44370d6b-4e71-5ef3-ac10-9617b2197f92
-- title:
--   Glue: Prod Glue of
-- statement:
--   The Glue construction uses the Prod Glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/KillCokOf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/KillCokOf.lean#L24-L26

import Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf LateralTheory.E.KillCokPf.Glue

theorem LateralTheory.E.KillCokPf.Glue.ProdGlue_of (hP : PushGlue) : ProdGlue := by sorry
