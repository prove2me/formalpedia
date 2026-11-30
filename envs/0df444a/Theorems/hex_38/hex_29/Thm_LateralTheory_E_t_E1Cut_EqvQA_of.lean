-- Prove2me | Theorems.hex_38.hex_29.Thm_LateralTheory_E_t_E1Cut_EqvQA_of
-- name    : LateralTheory.E.t_E1Cut.EqvQA_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:08.606906+00:00
-- url     : https://prove2.me/theorems/3829e3de-cb03-54f2-a0c7-593ff91864dc
-- title:
--   t E1 Cut: Eqv QA of
-- statement:
--   The t E1 Cut construction uses the Eqv QA of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvQAPf.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvQAPf.lean#L27-L51

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_1c.hex_ac.Def_Development_EtaleCohomology_EtaleSheaves_EqvQAPf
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
open LateralTheory.E.t_E1Cut

theorem LateralTheory.E.t_E1Cut.EqvQA_of (hAcyc : AcycQA) (hQA : QAClosed) (hH0 : EtaleDegreeZeroCohomologyEquivLocallyConstantFunctions) (hLC : LCGood) : EqvQA := by sorry
