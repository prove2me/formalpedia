-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.sgF_sgF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:07:57.464167+00:00
-- url     : https://prove2.me/submissions/408e4691-5b4e-43fa-b485-9971aebb7751

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_7e.hex_71.Thm_Formalism_L2_SG_Pf_AtPt_pSig_pSig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Zero K] {r : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution (w : Point K (r + 1)) (a : Fin (r + 1)) : sgF w (sgF w a) = a :=
  Fin.ext (pSig_pSig w.1 a.val)
end Formalism.L2.SG.Pf.AtPt
