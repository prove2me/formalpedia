-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_frame_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:23:28.581117+00:00
-- url     : https://prove2.me/submissions/a90f60fe-d888-4384-a7f5-cd6275473014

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (J x : ℤ) (hx : posOf n' x ∈ F.TT) (h0 : F.fr J 0 ≤ x)
    (k : ℕ) (hk : k < r) (hxk : x ≤ F.fr J k) : ∃ i, i < r ∧ x = F.fr J i := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := hV
  induction k with
  | zero => exact ⟨0, hk, le_antisymm hxk h0⟩
  | succ k ih =>
    by_cases h1 : x ≤ F.fr J k
    · exact ih (by omega) h1
    · by_cases h2 : x = F.fr J (k + 1)
      · exact ⟨k + 1, hk, h2⟩
      · exact absurd hx (h6 J k x hk (not_le.mp h1) (lt_of_le_of_ne hxk h2))
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
