-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.fr_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:42.398099+00:00
-- url     : https://prove2.me/submissions/aa56d3b4-3993-41ff-bda4-dd8d4502353c

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_5a.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ScaleSCoeffZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) :
    Function.Injective fun a : Fin r => F.fr j a.val := by
  obtain ⟨-, -, h3, -⟩ := hV
  have key : ∀ d a : ℕ, a + d + 1 < r → F.fr j a < F.fr j (a + d + 1) := by
    intro d
    induction d with
    | zero => intro a h; exact h3 j a h
    | succ d ih => intro a h; exact lt_trans (ih a (by omega)) (h3 j (a + d + 1) (by omega))
  intro a b hab
  have hab' : F.fr j a.val = F.fr j b.val := hab
  by_contra hne
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have ha := a.isLt
  have hb := b.isLt
  rcases lt_or_gt_of_ne hne' with h | h
  · have := key (b.val - a.val - 1) a.val (by omega)
    rw [show a.val + (b.val - a.val - 1) + 1 = b.val by omega] at this
    exact absurd hab' (ne_of_lt this)
  · have := key (a.val - b.val - 1) b.val (by omega)
    rw [show b.val + (a.val - b.val - 1) + 1 = a.val by omega] at this
    exact absurd hab'.symm (ne_of_lt this)
end Formalism.MainNotions.SelectionLemmas.Pf
