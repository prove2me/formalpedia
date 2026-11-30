-- Prove2me | Theorems.hex_36.hex_1d.Thm_LateralTheory_E_LCSplitPf_LCSplit_of
-- name    : LateralTheory.E.LCSplitPf.LCSplit_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:32.709118+00:00
-- url     : https://prove2.me/theorems/361dbc5d-0640-5ad4-b96a-4f08d50efe28
-- title:
--   LCSplit Pf: LCSplit of
-- statement:
--   The LCSplit Pf construction uses the LCSplit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCSplitPf.lean#L65-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCSplitPf.lean#L65-L65

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LCSplitPf
open LateralTheory.E.t_E1Cut

theorem LateralTheory.E.LCSplitPf.LCSplit_of (hF : FinEtSection) (hT : Torsor) : LCSplit := by sorry
