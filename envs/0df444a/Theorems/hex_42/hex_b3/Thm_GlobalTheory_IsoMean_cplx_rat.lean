-- Prove2me | Theorems.hex_42.hex_b3.Thm_GlobalTheory_IsoMean_cplx_rat
-- name    : GlobalTheory.IsoMean.cplx_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:15:45.477118+00:00
-- url     : https://prove2.me/theorems/42b3a85d-22b0-5c46-bfc5-4f83ff0d01ed
-- title:
--   Iso Mean: cplx rat
-- statement:
--   The Iso Mean construction uses the cplx rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeanXMulStarRat.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeanXMulStarRat.lean#L32-L35

import Mathlib
import Definitions.hex_a2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefIntegralEq
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoMean
variable {D : D7} (V W : HSp D) {k : ℕ} (B : Fin k → Matrix (Fin W.rank) (Fin V.rank) D.host.E)

theorem GlobalTheory.IsoMean.cplx_rat (c : Matrix (Fin 1) (Fin k) D.host.E) :
    cplx V W B (c.map (incA D)) = (∑ i, c 0 i • B i).map (incA D) := by sorry
