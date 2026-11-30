-- Prove2me | Theorems.hex_3f.hex_31.Thm_GlobalTheory_HWL_Disc_Ev_mul
-- name    : GlobalTheory.HWL.Disc.Ev.mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:54:07.884149+00:00
-- url     : https://prove2.me/theorems/3f31b41d-f689-510c-9762-aa814fd782c6
-- title:
--   Ev: mul
-- statement:
--   The Ev construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L138-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L138-L153

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]
variable [CompleteSpace K]

theorem GlobalTheory.HWL.Disc.Ev.mul {y a b e f : K⟦X⟧} (hy : ‖constantCoeff y‖ < 1) (ha : SC a) (hb : SC b)
    (he : Ev y a e) (hf : Ev y b f) : Ev y (a * b) (e * f) := by sorry
