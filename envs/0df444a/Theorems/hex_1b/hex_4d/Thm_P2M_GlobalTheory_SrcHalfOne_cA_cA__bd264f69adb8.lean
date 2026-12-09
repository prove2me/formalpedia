-- Prove2me | Theorems.hex_1b.hex_4d.Thm_P2M_GlobalTheory_SrcHalfOne_cA_cA__bd264f69adb8
-- name    : P2M_GlobalTheory_SrcHalfOne_cA_cA__bd264f69adb8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:43:34.323685+00:00
-- url     : https://prove2.me/theorems/1b4d71f1-c099-5a7f-b310-80c5fbaca468
-- title:
--   P2 M Global Theory Src Half One c A c A  bd264f69adb8: P2 M Global Theory Src Half One c A c A  bd264f69adb8
-- statement:
--   The P2 M Global Theory Src Half One c A c A  bd264f69adb8 construction uses the P2 M Global Theory Src Half One c A c A  bd264f69adb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianActionColumnBase.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianActionColumnBase.lean#L18-L18

import Mathlib
import Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
import Definitions.hex_10.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianActionColumnBase
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil GlobalTheory.LocFrame
open GlobalTheory.EmbChart (idem)
open GlobalTheory.StepData (LatFrame)
open GlobalTheory.RootEx (colE rowE)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (schT schM)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SrcHalfOne
open GlobalTheory.EmbChart (tensAt atPlace)
open GlobalTheory.AdelicU (splitProj compFin isCMExt_host)
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}

theorem P2M_GlobalTheory_SrcHalfOne_cA_cA__bd264f69adb8 (z : AE D) : cA D (cA D z) = z := by sorry

alias «GlobalTheory».«SrcHalfOne».«cA_cA'» := P2M_GlobalTheory_SrcHalfOne_cA_cA__bd264f69adb8
