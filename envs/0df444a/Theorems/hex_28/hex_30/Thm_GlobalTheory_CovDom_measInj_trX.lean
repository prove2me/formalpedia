-- Prove2me | Theorems.hex_28.hex_30.Thm_GlobalTheory_CovDom_measInj_trX
-- name    : GlobalTheory.CovDom.measInj_trX
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:33:23.841306+00:00
-- url     : https://prove2.me/theorems/28304e9f-9023-5c34-a532-19e780056968
-- title:
--   Cov Dom: meas Inj tr X
-- statement:
--   The Cov Dom construction uses the meas Inj tr X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetTransportedRealPointsImage.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetTransportedRealPointsImage.lean#L23-L33

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_b1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetTransportedRealPointsImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDom
variable {D : D7}

theorem GlobalTheory.CovDom.measInj_trX (X : HidaSetting D) {θ : ℝ} (C : Choice X θ) : Function.Injective (trX X C) := by sorry
