-- Prove2me | Theorems.hex_42.hex_36.Thm_LateralTheory_E_LeafLinePf_sec_line
-- name    : LateralTheory.E.LeafLinePf.sec_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:24.045127+00:00
-- url     : https://prove2.me/theorems/423673a7-5a4c-5e90-bd36-41e25693dc89
-- title:
--   Leaf Line Pf: sec line
-- statement:
--   The Leaf Line Pf construction uses the sec line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L58-L74

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf

theorem LateralTheory.E.LeafLinePf.sec_line : sec ≫ PGL.line 1 = 𝟙 (ofCat (glCat 1)) := by sorry
