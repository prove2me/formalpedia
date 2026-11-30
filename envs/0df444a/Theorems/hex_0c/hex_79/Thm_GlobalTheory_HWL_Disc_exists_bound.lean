-- Prove2me | Theorems.hex_0c.hex_79.Thm_GlobalTheory_HWL_Disc_exists_bound
-- name    : GlobalTheory.HWL.Disc.exists_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:16:29.947286+00:00
-- url     : https://prove2.me/theorems/0c795e77-a055-5983-8942-b847a0f7369a
-- title:
--   Disc: exists bound
-- statement:
--   The Disc construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L108-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L108-L123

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

theorem GlobalTheory.HWL.Disc.exists_bound {y : K⟦X⟧} (hy : ‖constantCoeff y‖ < 1) (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ ∀ m, ‖coeff k (y ^ m)‖ ≤ r ^ m * C := by sorry
