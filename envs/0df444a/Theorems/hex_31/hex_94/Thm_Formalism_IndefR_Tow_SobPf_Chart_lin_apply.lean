-- Prove2me | Theorems.hex_31.hex_94.Thm_Formalism_IndefR_Tow_SobPf_Chart_lin_apply
-- name    : Formalism.IndefR.Tow.SobPf.Chart.lin_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:50.103622+00:00
-- url     : https://prove2.me/theorems/3194c580-574a-5489-ac52-b077e6eef126
-- title:
--   Chart: lin apply
-- statement:
--   The Chart construction uses the lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/HasStrictFDerivAtOneProd.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/HasStrictFDerivAtOneProd.lean#L44-L47

import Definitions.hex_c8.hex_a8.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtCay
import Definitions.hex_c0.hex_61.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtOneProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.Chart.lin_apply {d : ℕ} (Y : Fin d → Matrix (Fin n) (Fin n) ℂ) (t : Fin d → ℝ) :
    lin Y t = ∑ i, t i • Y i := by sorry
