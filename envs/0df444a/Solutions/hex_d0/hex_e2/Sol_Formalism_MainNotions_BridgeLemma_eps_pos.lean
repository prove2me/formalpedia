-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.eps_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:59:31.834879+00:00
-- url     : https://prove2.me/submissions/5d94f121-1c7d-4ec7-934e-494f7bff3e1a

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
theorem _root_.solution (Fm : FamP eps) : 0 < eps := by
  obtain ⟨i0⟩ := Fm.Ix_zero
  have h := (Fm.L 0 i0).sc.eps_pos
  rwa [Fm.L_eps] at h
end Formalism.MainNotions.BridgeLemma
