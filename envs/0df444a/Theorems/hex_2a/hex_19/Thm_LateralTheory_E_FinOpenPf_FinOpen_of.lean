-- Prove2me | Theorems.hex_2a.hex_19.Thm_LateralTheory_E_FinOpenPf_FinOpen_of
-- name    : LateralTheory.E.FinOpenPf.FinOpen_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:32.294344+00:00
-- url     : https://prove2.me/theorems/2a1949f4-e403-56c5-a1a8-6d79ef0f27ff
-- title:
--   Fin Open Pf: Fin Open of
-- statement:
--   The Fin Open Pf construction uses the Fin Open of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FinOpenPf.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FinOpenPf.lean#L17-L37

import Definitions.hex_5f.hex_b0.Def_Development_EtaleCohomology_EtaleSheaves_FinEtSectionPf
import Definitions.hex_61.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_FinOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.FinOpenPf

theorem LateralTheory.E.FinOpenPf.FinOpen_of : LateralTheory.E.FinEtSectionPf.FinOpen := by sorry
