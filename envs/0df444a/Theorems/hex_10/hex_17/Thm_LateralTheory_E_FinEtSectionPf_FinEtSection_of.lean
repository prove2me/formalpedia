-- Prove2me | Theorems.hex_10.hex_17.Thm_LateralTheory_E_FinEtSectionPf_FinEtSection_of
-- name    : LateralTheory.E.FinEtSectionPf.FinEtSection_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:35.353776+00:00
-- url     : https://prove2.me/theorems/10171267-4f89-565b-8812-c793e38d78cd
-- title:
--   Fin Et Section Pf: Fin Et Section of
-- statement:
--   The Fin Et Section Pf construction uses the Fin Et Section of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FinEtSectionPf.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FinEtSectionPf.lean#L29-L33

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_5f.hex_b0.Def_Development_EtaleCohomology_EtaleSheaves_FinEtSectionPf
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
open LateralTheory LateralTheory.E LateralTheory.E.FinEtSectionPf

theorem LateralTheory.E.FinEtSectionPf.FinEtSection_of (hL : LateralTheory.E.t_E1Cut.EtLift) (hA : LateralTheory.E.t_E1Cut.EtAIC) (hP : Pieces) (hF : FinOpen) (hG : Glue) : LateralTheory.E.t_E1Cut.FinEtSection := by sorry
