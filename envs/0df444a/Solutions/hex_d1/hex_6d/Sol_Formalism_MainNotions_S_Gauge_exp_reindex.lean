-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.exp_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:44:18.231874+00:00
-- url     : https://prove2.me/submissions/9b5da323-5135-43c9-95fa-cbb1e3cd913d

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Definitions.hex_fd.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (e : α ≃ β) (X : Matrix α α ℂ) :
    NormedSpace.exp (reindex e e X) = reindex e e (NormedSpace.exp X) := by
  letI : NormedRing (Matrix α α ℂ) := Matrix.linftyOpNormedRing
  letI : NormedRing (Matrix β β ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix α α ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℂ (Matrix β β ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix α α ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix β β ℂ) := Matrix.linftyOpNormedAlgebra
  have hc : Continuous (Matrix.reindexAlgEquiv ℂ ℂ e) := by
    show Continuous fun M : Matrix α α ℂ => M.submatrix e.symm e.symm
    exact continuous_id.matrix_submatrix _ _
  exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e) hc X).symm
end Formalism.MainNotions.S.Gauge
