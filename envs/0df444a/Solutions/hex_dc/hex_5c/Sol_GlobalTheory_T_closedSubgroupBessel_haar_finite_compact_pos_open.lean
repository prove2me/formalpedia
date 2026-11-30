-- Prove2me | solution 1 for GlobalTheory.T.closedSubgroupBessel_haar_finite_compact_pos_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:48:03.892815+00:00
-- url     : https://prove2.me/submissions/8707f4d4-4655-48a5-99f0-c04bcfa14906

import Mathlib
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpen
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (S : Set (Mat k r)) (μ : Measure (Mt k r)), IsClosedSub k r S → IsHaarOn S μ → (∀ C : Set (Mt k r), IsCompact C → μ C < ⊤) ∧ (∀ U : Set (Mt k r), IsOpen U → (∃ x ∈ U, Matrix.of x ∈ S) → 0 < μ U) := by
  first | exact @GlobalTheory.SgInf.haarOn_locFinite_openPos | exact GlobalTheory.SgInf.haarOn_locFinite_openPos | (intros; apply GlobalTheory.SgInf.haarOn_locFinite_openPos <;> assumption)
end _root_.GlobalTheory.T
