-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PointMatrixPhases.ptMat_mapPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:50.405232+00:00
-- url     : https://prove2.me/submissions/728d1537-4802-4b7c-8ab9-7a9ef0983ff4

import Mathlib
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Theorems.hex_c3.hex_61.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_ptEntry_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PointMatrixPhases
open Formalism.MainNotions.S Formalism.L2.SG.Pf
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf.PointMatrixPhases
theorem _root_.solution {K' : Type} [Field K'] (f : K →+* K') (p : Point K N) : ptMat (mapPt f p) = (ptMat p).map f := by
  ext a b
  exact ptEntry_map f p.1 a.val b.val
end Formalism.L2.SG.Pf.PointMatrixPhases
