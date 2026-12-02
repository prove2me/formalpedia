-- Prove2me | Theorems.hex_1c.hex_c2.Thm_LateralTheory_E_KillCokPf_Asm_Assemble_of
-- name    : LateralTheory.E.KillCokPf.Asm.Assemble_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:20.7405+00:00
-- url     : https://prove2.me/theorems/1cc2c033-dde5-5942-9fd6-c45310ddd849
-- title:
--   Asm: Assemble of
-- statement:
--   The Asm construction uses the Assemble of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/AssembleOf.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/AssembleOf.lean#L32-L48

import Definitions.hex_b0.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling
import Definitions.hex_33.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_FiniteSubcover
import Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf LateralTheory.E.KillCokPf.Asm

theorem LateralTheory.E.KillCokPf.Asm.Assemble_of (hG : ProdGlue) : LateralTheory.E.KillCokPf.Assemble := by sorry
