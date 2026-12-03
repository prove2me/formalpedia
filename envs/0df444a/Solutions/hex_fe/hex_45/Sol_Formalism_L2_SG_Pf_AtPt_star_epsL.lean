-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.star_epsL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:01:27.846222+00:00
-- url     : https://prove2.me/submissions/b0cb846e-f0d4-49f1-82c1-e64b6f7b1c7d

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution (l : ℕ) (hl : l ≤ D.R.rS + 1) : star (epsL (D := D) D.R.rS l hl) = epsL (D := D) D.R.rS l hl := by
  unfold epsL
  rw [star_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [star_pow, star_neg, star_one]
end Formalism.L2.SG.Pf.AtPt
