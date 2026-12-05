-- Prove2me | Theorems.hex_06.hex_09.Thm_GlobalTheory_IsoCompl_trace_single_mul
-- name    : GlobalTheory.IsoCompl.trace_single_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:47:39.331457+00:00
-- url     : https://prove2.me/theorems/06099abf-1133-5bf0-8cca-49795f1a988a
-- title:
--   Iso Compl: trace single mul
-- statement:
--   The Iso Compl construction uses the trace single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L286-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L286-L288

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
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
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel

theorem GlobalTheory.IsoCompl.trace_single_mul {D : D7} {a b : ℕ} (r : Fin a) (s : Fin b) (t : AE D) (M : Mx D a b) :
    (Matrix.single s r t * M).trace = t * M r s := by sorry
