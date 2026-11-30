-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittaker_d__neg_left_d23617d31bd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:19:07.990084+00:00
-- url     : https://prove2.me/submissions/cb05ee4c-d168-4155-a9a5-c3b73a9bc914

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
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (X : gl2) (u : H) : dπ σ (-X) u = -dπ σ X u :=
  hGL2.derivOp_neg_left _ X u
end GroundTheory.Automorphic.ArchWhittaker
