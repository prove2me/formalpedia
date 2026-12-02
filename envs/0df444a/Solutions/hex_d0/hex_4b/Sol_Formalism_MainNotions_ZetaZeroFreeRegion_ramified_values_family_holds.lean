-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.ramified_values_family_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:56.808643+00:00
-- url     : https://prove2.me/submissions/2462e449-e2d2-48ff-89f2-4341fd061764

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_63.hex_80.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_zero_window_bound_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution (Fm : DFamP) (ε0 : ℝ) : ZetaZeroFreeRegion.FamilyRamifiedPrimeValues Fm ε0 := by
  intro ε h0 h1 _
  exact ⟨2, one_lt_two, fun x _ i => ZetaZeroFreeRegion.zero_window_bound_holds _⟩
end _root_.Formalism.MainNotions.ZetaZeroFreeRegion
end Formalism.MainNotions.GlobalTheoryTheory
