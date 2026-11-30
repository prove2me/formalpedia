-- Prove2me | Theorems.hex_2c.hex_75.Thm_LateralTheory_E_QAClosedPf_aic_away
-- name    : LateralTheory.E.QAClosedPf.aic_away
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:39.710494+00:00
-- url     : https://prove2.me/theorems/2c75ea14-abe0-5f9e-93d2-ddbcabd7f3ae
-- title:
--   QAClosed Pf: aic away
-- statement:
--   The QAClosed Pf construction uses the aic away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QAClosedPf.lean#L19-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QAClosedPf.lean#L19-L57

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_e9.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_QAClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.QAClosedPf
open LateralTheory.E.t_E1Cut

theorem LateralTheory.E.QAClosedPf.aic_away {T : Type} [CommRing T] [IsDomain T] (hT : AIC T) (t : T) (ht : t ≠ 0) :
    AIC (Localization.Away t) := by sorry
