-- Prove2me | Theorems.hex_05.hex_8b.Thm_LateralTheory_E_HensIdemCut_goal_of
-- name    : LateralTheory.E.HensIdemCut.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:07:26.000729+00:00
-- url     : https://prove2.me/theorems/058bd66c-6e04-5fce-ae07-45b3d7dd51a2
-- title:
--   Hens Idem Cut: goal of
-- statement:
--   The Hens Idem Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensIdemCut.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensIdemCut.lean#L24-L38

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_da.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_HensIdemCut
import Theorems.hex_6a.hex_91.Thm_LateralTheory_E_t_E1Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.HensIdemCut

theorem LateralTheory.E.HensIdemCut.goal_of (hJ : LJac) (hM : LMonic) (hF : LFactor) (hI : LIdem) : LateralTheory.E.t_E1Cut.HensIdem := by sorry
