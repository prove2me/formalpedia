-- Prove2me | Theorems.hex_0c.hex_c4.Thm_LateralTheory_E_LCSplitPf_LCSplit_of_idem
-- name    : LateralTheory.E.LCSplitPf.LCSplit_of_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:11.731817+00:00
-- url     : https://prove2.me/theorems/0cc49d52-f723-564a-8a83-75c0250f099d
-- title:
--   LCSplit Pf: LCSplit of idem
-- statement:
--   The LCSplit Pf construction uses the LCSplit of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCSplitPf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCSplitPf.lean#L19-L23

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

theorem LateralTheory.E.LCSplitPf.LCSplit_of_idem (hF : FinEtSection) (hI : Idem) (hT : Torsor) : LCSplit := by sorry
