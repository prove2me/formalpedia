-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.ownEv_intro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:07:56.322876+00:00
-- url     : https://prove2.me/submissions/18edb9c8-4a1e-4ecf-ba58-0dba47c73caa

import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {P : ℝ → ℝ → ∀ x, Fm.Ix x → Prop} (x0 : ℝ)
    (h : ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, P (sC' Fm) (sCl Fm) x i) : OwnEv Fm P := by
  refine ⟨max x0 (Fm.x1 + 1), fun x hx i => h x (le_trans (le_max_left _ _) hx) ?_ i⟩
  linarith [le_max_right x0 (Fm.x1 + 1)]
end Formalism.MainNotions.BridgeLemma
