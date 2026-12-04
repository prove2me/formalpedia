-- Prove2me | solution 1 for Formalism.L2.SG.Pf.termLoc_gPtC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:32:40.341689+00:00
-- url     : https://prove2.me/submissions/bec138b7-16e7-48bc-bfa9-f486e79f913a

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_3b.hex_53.Thm_Formalism_L2_SG_Pf_AtPt_gval_eq_aux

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.AtPt
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (Y : TermTie D) (u u' : D.what₂.Word) (hconv : PtOfConv D u u') : GPtC D u u' := by
  intro γ
  constructor
  · rintro ⟨hG, hrel⟩
    rw [← gval_eq_aux Y γ hG hrel, ← Y.G_eq γ]
    exact (map_ne_zero _).2 hG
  · intro h
    by_contra hn
    exact h (hconv γ hn)
end Formalism.L2.SG.Pf
