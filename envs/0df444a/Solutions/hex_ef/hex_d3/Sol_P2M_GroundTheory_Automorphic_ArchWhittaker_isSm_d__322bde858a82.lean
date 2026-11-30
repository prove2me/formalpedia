-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:07:42.724705+00:00
-- url     : https://prove2.me/submissions/7f280a49-465d-4869-826f-fe4cf28f4021

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {v : H} (hv : IsSm σ v) (X : gl2) : IsSm σ (dπ σ X v) :=
  hGL2.isSmoothVector_derivOp (πσ σ) hv X
end GroundTheory.Automorphic.ArchWhittaker
