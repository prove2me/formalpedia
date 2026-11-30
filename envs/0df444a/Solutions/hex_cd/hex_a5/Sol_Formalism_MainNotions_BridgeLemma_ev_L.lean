-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.ev_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:10:14.863032+00:00
-- url     : https://prove2.me/submissions/20e1c55b-c67b-46fc-83c0-a76d8d6a1cc7

import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_b6.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_sc_L
import Theorems.hex_fa.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_ev_rpow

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
theorem _root_.solution (K : ℝ) : ∃ x0 : ℝ, Fm.x1 < x0 ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, K ≤ (Fm.L x i).sc.L := by
  obtain ⟨x0, -, hx0⟩ := ev_rpow (eps_pos Fm) K
  refine ⟨max x0 (Fm.x1 + 1), by linarith [le_max_right x0 (Fm.x1 + 1)], fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by linarith [le_max_right x0 (Fm.x1 + 1)]
  rw [sc_L Fm hx1 i]
  exact hx0 x (le_trans (le_max_left _ _) hx)
end Formalism.MainNotions.BridgeLemma
