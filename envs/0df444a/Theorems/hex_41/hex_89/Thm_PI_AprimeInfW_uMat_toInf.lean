-- Prove2me | Theorems.hex_41.hex_89.Thm_PI_AprimeInfW_uMat_toInf
-- name    : PI.AprimeInfW.uMat_toInf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:21:12.181487+00:00
-- url     : https://prove2.me/theorems/41891a95-01ec-5986-933a-6a3ffbc30b31
-- title:
--   Aprime Inf W: u Mat to Inf
-- statement:
--   The Aprime Inf W construction uses the u Mat to Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/StdConjExOfWitt.lean#L95-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/StdConjExOfWitt.lean#L95-L107

import Mathlib
import Definitions.hex_49.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FixIffSpan
import Definitions.hex_b8.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_StdConjExOfWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
  Formalism.L2.SG.Measures
open scoped TensorProduct Matrix

theorem PI.AprimeInfW.uMat_toInf {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (x : X.B.I.Ginf)
    (v : InfinitePlace X.B.I.F) :
    uMat (x v) = (X.B.I.P v)⁻¹ * (((HA.mat (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (X.toInf hb x) :
      GL (Fin X.B.I.n) (Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E)) :
      Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E))).map (PI.AprimeInfU.thetaInf X v) *
      X.B.I.P v := by sorry
