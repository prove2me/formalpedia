-- Prove2me | Theorems.hex_41.hex_74.Thm_GlobalTheory_LastSteps_isUnit_det_of_stab
-- name    : GlobalTheory.LastSteps.isUnit_det_of_stab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:31.337509+00:00
-- url     : https://prove2.me/theorems/4174ae29-1ebb-5060-b8a9-d5fc70016193
-- title:
--   Last Steps: is Unit det of stab
-- statement:
--   The Last Steps construction uses the is Unit det of stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L287-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L287-L294

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.LastSteps.isUnit_det_of_stab {N : ℕ} {e : ℕ → ℤ} {g : Sp E N ≃ₗ[E] Sp E N} (h : g ∈ stabL E N (LocE.sclLat P (qOf P) N e)) :
    IsUnit (redP P ((LinearEquiv.det g : Eˣ) : E)) := by sorry
