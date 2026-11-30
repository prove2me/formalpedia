-- Prove2me | Theorems.hex_0f.hex_b9.Thm_LateralTheory_E_ChartAcycPf_acyc_of_iso
-- name    : LateralTheory.E.ChartAcycPf.acyc_of_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:57.704834+00:00
-- url     : https://prove2.me/theorems/0fb9d00e-a65f-556f-b4c1-bbda2a876436
-- title:
--   Chart Acyc Pf: acyc of iso
-- statement:
--   The Chart Acyc Pf construction uses the acyc of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L8-L15

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_dd.hex_85.Def_Development_EtaleCohomology_EtaleSheaves_ChartAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut
open LateralTheory LateralTheory.E LateralTheory.E.ChartAcycPf

theorem LateralTheory.E.ChartAcycPf.acyc_of_iso {q : ℕ} {E E' : Spc} (e : E ≅ E') (h : Acyc q E') : Acyc q E := by sorry
