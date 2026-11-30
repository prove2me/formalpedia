-- Prove2me | Theorems.hex_02.hex_d0.Thm_LateralTheory_E_DiagCompPf_DiagComp_of
-- name    : LateralTheory.E.DiagCompPf.DiagComp_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:30.553431+00:00
-- url     : https://prove2.me/theorems/02d0b4cc-5475-4d13-80ee-232e13d2900a
-- title:
--   Diag Comp Pf: Diag Comp of
-- statement:
--   The Diag Comp Pf construction uses the Diag Comp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagCompPf.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagCompPf.lean#L27-L37

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_26.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_DiagCompPf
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
open LateralTheory LateralTheory.E LateralTheory.E.DiagCompPf

theorem LateralTheory.E.DiagCompPf.DiagComp_of : DiagComp := by sorry
