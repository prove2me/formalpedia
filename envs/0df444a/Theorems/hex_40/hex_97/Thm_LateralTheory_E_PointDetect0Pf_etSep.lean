-- Prove2me | Theorems.hex_40.hex_97.Thm_LateralTheory_E_PointDetect0Pf_etSep
-- name    : LateralTheory.E.PointDetect0Pf.etSep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:02.44014+00:00
-- url     : https://prove2.me/theorems/409732c5-88db-53bd-a15f-ef439ce2ac74
-- title:
--   Point Detect0 Pf: et Sep
-- statement:
--   The Point Detect0 Pf construction uses the et Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointDetect0Of.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointDetect0Of.lean#L23-L34

import Definitions.hex_2f.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocStalkPf
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_PointDetect0Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.PointDetect0Pf

theorem LateralTheory.E.PointDetect0Pf.etSep : EtSep := by sorry
