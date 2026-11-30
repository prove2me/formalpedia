-- Prove2me | Theorems.hex_00.hex_36.Thm_GlobalTheory_FlagMeas_rk_eq
-- name    : GlobalTheory.FlagMeas.rk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:49:53.343606+00:00
-- url     : https://prove2.me/theorems/0036f5f1-e3a1-5176-bbeb-e6e86df0c100
-- title:
--   Flag Meas: rk eq
-- statement:
--   The Flag Meas construction uses the rk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L130-L131

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.rk_eq (I : AutInst) (x : I.GA) (N : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hN : N.FG) :
    rk (rho I x) N = Module.finrank ℚ I.E * rkK N := by sorry
