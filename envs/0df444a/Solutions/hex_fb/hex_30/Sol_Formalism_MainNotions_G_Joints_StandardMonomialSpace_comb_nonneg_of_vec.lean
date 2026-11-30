-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_nonneg_of_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:28.202179+00:00
-- url     : https://prove2.me/submissions/c162ee3b-b867-4533-ab62-e9b308dc1679

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {n N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} (P : PPath n N LL B) (k : Fin (N + 1))
    (h : ∀ l : Fin N, l.val < k.val → LL.vec l = true) : ∀ a, 0 ≤ P.mu k a := by
  induction k using Fin.induction with
  | zero => intro a; rw [P.zero]; exact le_rfl
  | succ l ih =>
    have ih' := ih (fun l' hl' => h l' (by
      have h1 : l'.val < l.val := hl'
      show l'.val < l.val + 1
      omega))
    have hv := h l (by show l.val < l.val + 1; omega)
    have hs := P.step l
    rw [if_pos hv] at hs
    intro a
    exact (ih' a).trans (hs.1 a)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
