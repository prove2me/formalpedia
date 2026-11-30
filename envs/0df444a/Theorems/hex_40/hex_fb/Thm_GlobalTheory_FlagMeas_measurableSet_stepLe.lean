-- Prove2me | Theorems.hex_40.hex_fb.Thm_GlobalTheory_FlagMeas_measurableSet_stepLe
-- name    : GlobalTheory.FlagMeas.measurableSet_stepLe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:49:55.310086+00:00
-- url     : https://prove2.me/theorems/40fb5422-6152-5e9d-8703-3760d8a68f1e
-- title:
--   Flag Meas: measurable Set step Le
-- statement:
--   The Flag Meas construction uses the measurable Set step Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L288-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L288-L300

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

theorem GlobalTheory.FlagMeas.measurableSet_stepLe (I : AutInst) (g : I.GA → ℝ) (hg : Measurable g)
    (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) : MeasurableSet {x | S = stepLe I x (g x)} := by sorry
