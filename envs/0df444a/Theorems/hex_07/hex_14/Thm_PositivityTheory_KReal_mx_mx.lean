-- Prove2me | Theorems.hex_07.hex_14.Thm_PositivityTheory_KReal_mx_mx
-- name    : PositivityTheory.KReal.mx_mx
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:30:30.167707+00:00
-- url     : https://prove2.me/theorems/0714fa4d-61b5-461a-b619-65adb952c3ed
-- title:
--   KReal: mx mx
-- statement:
--   The KReal construction uses the mx mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/FockAct1FockAct2Commute.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/FockAct1FockAct2Commute.lean#L91-L95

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

theorem PositivityTheory.KReal.mx_mx (a b : σ) :
    (LinearMap.mulLeft ℂ (X a) * LinearMap.mulLeft ℂ (X b) : Module.End ℂ (MvPolynomial σ ℂ)) =
      LinearMap.mulLeft ℂ (X b) * LinearMap.mulLeft ℂ (X a) := by sorry
