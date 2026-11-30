-- Prove2me | Theorems.hex_17.hex_6c.Thm_PositivityTheory_KReal_pd_pd
-- name    : PositivityTheory.KReal.pd_pd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:30:23.467992+00:00
-- url     : https://prove2.me/theorems/176c1740-9993-4710-8c80-37bff1349fea
-- title:
--   KReal: pd pd
-- statement:
--   The KReal construction uses the pd pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/FockAct1FockAct2Commute.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/FockAct1FockAct2Commute.lean#L79-L89

import Mathlib
import Definitions.hex_28.hex_e4.Def_Formalism_PeriodIntegrals_JointBlockShapes_JointShape
import Definitions.hex_ed.hex_24.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_FockAct1FockAct2Commute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial FockH1Action
open PositivityTheory PositivityTheory.KReal
variable {σ : Type*} [DecidableEq σ]

theorem PositivityTheory.KReal.pd_pd (a b : σ) :
    ((pderiv a).toLinearMap * (pderiv b).toLinearMap : Module.End ℂ (MvPolynomial σ ℂ)) =
      (pderiv b).toLinearMap * (pderiv a).toLinearMap := by sorry
