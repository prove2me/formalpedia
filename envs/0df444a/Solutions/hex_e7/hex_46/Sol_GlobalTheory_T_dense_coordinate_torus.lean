-- Prove2me | solution 1 for GlobalTheory.T.dense_coordinate_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:44.915599+00:00
-- url     : https://prove2.me/submissions/f69d76f4-2047-4628-a7e3-84f340052b55

import Mathlib
import Definitions.hex_fc.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorus
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_b4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorusStatement
import Theorems.hex_2c.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_dense_forall_coord_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ n : ℕ, Dense {z : Fin n → ℂ | ∀ i, z i ≠ 0} := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.Flat.dense_forall_coord_ne_zero | exact GlobalTheory.CompanionTheory.Ar.PB.Flat.dense_forall_coord_ne_zero | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.Flat.dense_forall_coord_ne_zero <;> assumption)
end _root_.GlobalTheory.T
