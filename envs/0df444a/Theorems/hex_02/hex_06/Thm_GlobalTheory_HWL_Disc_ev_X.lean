-- Prove2me | Theorems.hex_02.hex_06.Thm_GlobalTheory_HWL_Disc_ev_X
-- name    : GlobalTheory.HWL.Disc.ev_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:16:50.079399+00:00
-- url     : https://prove2.me/theorems/0206374c-4e74-505e-a806-17acb088592b
-- title:
--   Disc: ev X
-- statement:
--   The Disc construction uses the ev X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L155-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L155-L155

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

theorem GlobalTheory.HWL.Disc.ev_X (y : K⟦X⟧) : Ev y X y := by sorry
