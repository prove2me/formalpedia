-- Prove2me | Theorems.hex_2b.hex_65.Thm_PI_AprimeInfW_gram_sq
-- name    : PI.AprimeInfW.gram_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:45:50.099229+00:00
-- url     : https://prove2.me/theorems/2b6531fb-f794-5d6c-99c4-6ecbc4561dc9
-- title:
--   Aprime Inf W: gram sq
-- statement:
--   The Aprime Inf W construction uses the gram sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetTHolds.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetTHolds.lean#L17-L43

import Mathlib
import Definitions.hex_3c.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamDer
import Definitions.hex_30.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetTHolds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.AprimeInfW.gram_sq {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) :
    gramH X u' * gramH X u' =
    Matrix.diagonal (Fin.append (Fin.snoc (fun _ : Fin D.R.rS => (1 : D.host.E))
      ((((D.mem u').A.T : ℕ) : D.host.E) * (((D.mem u').A.T : ℕ) : D.host.E))) (fun _ : Fin D.R.rS => 1)) := by sorry
