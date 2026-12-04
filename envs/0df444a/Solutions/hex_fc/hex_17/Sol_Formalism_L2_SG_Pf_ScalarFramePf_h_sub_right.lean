-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.h_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:20.368772+00:00
-- url     : https://prove2.me/submissions/01bc4aa0-60a4-4ce4-9489-638d90e4dddc

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Theorems.hex_5f.hex_a5.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_add_right
import Theorems.hex_f4.hex_c6.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_neg_right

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (x y y' : V) : H.h x (y - y') = H.h x y - H.h x y' := by
  rw [sub_eq_add_neg, h_add_right H, h_neg_right H, ← sub_eq_add_neg]
end Formalism.L2.SG.Pf.ScalarFramePf
