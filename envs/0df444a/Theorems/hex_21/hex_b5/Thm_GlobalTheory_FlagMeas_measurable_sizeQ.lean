-- Prove2me | Theorems.hex_21.hex_b5.Thm_GlobalTheory_FlagMeas_measurable_sizeQ
-- name    : GlobalTheory.FlagMeas.measurable_sizeQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:21.409558+00:00
-- url     : https://prove2.me/theorems/21b52a0b-e3b5-4cfe-b957-01d45465a810
-- title:
--   Flag Meas: measurable size Q
-- statement:
--   The Flag Meas construction uses the measurable size Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L192-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L192-L218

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

theorem GlobalTheory.FlagMeas.measurable_sizeQ (I : AutInst) (A B : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hA : A.FG)
    (h : ∀ x, IsSat (rho I x) A B) (hne : B ≠ A) :
    Measurable fun x : I.GA => sizeQ (bas I) (frm I x) A B := by sorry
