-- Prove2me | solution 1 for Formalism.MainNotions.S.LargeEv.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:04:13.131298+00:00
-- url     : https://prove2.me/submissions/f419595c-51f8-490b-a90e-354a324d9ae2

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.MainNotions
variable {eps : ℝ}
namespace Formalism.MainNotions.S
namespace LargeEv
theorem _root_.solution {Fm : FamP eps} {P Q : ℝ → ℝ → ∀ x, Fm.Ix x → Prop}
    (hP : LargeEv Fm P) (hQ : LargeEv Fm Q) : LargeEv Fm (fun C' Cl x i => P C' Cl x i ∧ Q C' Cl x i) := by
  obtain ⟨a, b, c, ha⟩ := hP
  obtain ⟨a', b', c', hb⟩ := hQ
  refine ⟨max a a', max b b', max c c', fun C' hC Cl hCl x hx i => ⟨?_, ?_⟩⟩
  · exact ha C' (le_of_max_le_left hC) Cl (le_of_max_le_left hCl) x (le_of_max_le_left hx) i
  · exact hb C' (le_of_max_le_right hC) Cl (le_of_max_le_right hCl) x (le_of_max_le_right hx) i
end LargeEv
end Formalism.MainNotions.S
