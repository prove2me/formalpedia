-- Prove2me | Theorems.hex_2f.hex_e0.Thm_LateralTheory_E_DiagIdPf_DiagId_of
-- name    : LateralTheory.E.DiagIdPf.DiagId_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:08.397186+00:00
-- url     : https://prove2.me/theorems/2fe0dd50-4f75-5558-b53f-2da6869d13a0
-- title:
--   Diag Id Pf: Diag Id of
-- statement:
--   The Diag Id Pf construction uses the Diag Id of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagIdPf.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagIdPf.lean#L21-L25

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_45.hex_d1.Def_Development_EtaleCohomology_EtaleSheaves_DiagIdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.DiagIdPf

theorem LateralTheory.E.DiagIdPf.DiagId_of : LateralTheory.E.PartDiagCut.DiagId := by sorry
