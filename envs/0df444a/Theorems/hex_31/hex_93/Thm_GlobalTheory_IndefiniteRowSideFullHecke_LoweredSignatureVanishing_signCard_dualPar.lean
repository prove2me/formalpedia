-- Prove2me | Theorems.hex_31.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LoweredSignatureVanishing_signCard_dualPar
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LoweredSignatureVanishing.signCard_dualPar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:09:20.95362+00:00
-- url     : https://prove2.me/theorems/319368f1-e3d1-5661-bd10-07c1bea82836
-- title:
--   Lowered Signature Vanishing: sign Card dual Par
-- statement:
--   The Lowered Signature Vanishing construction uses the sign Card dual Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/LoweredSignatureVanishing.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/LoweredSignatureVanishing.lean#L40-L45

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_19.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LoweredSignatureVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Chain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LoweredSignatureVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LoweredSignatureVanishing.signCard_dualPar (S : SPar) (b : Bool) : signCard (dualPar S) b = signCard S b := by sorry
