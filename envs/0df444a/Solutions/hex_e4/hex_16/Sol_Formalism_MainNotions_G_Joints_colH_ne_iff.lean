-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.colH_ne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:25:57.423907+00:00
-- url     : https://prove2.me/submissions/836f492c-e4d9-4509-91f2-d0eebc6abd9d

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_50.hex_9b.Thm_Formalism_MainNotions_G_Joints_colH_strip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {n : ℕ} {nu mu : Fin n → ℤ} (h : ∀ a, nu a ≤ mu a) (c : ℤ) :
    colH nu c ≠ colH mu c ↔ ∃ a, nu a < c ∧ c ≤ mu a := by
  rw [colH_strip h c]
  constructor
  · intro hne
    have h0 : (univ.filter fun a => nu a < c ∧ c ≤ mu a).card ≠ 0 := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    exact ⟨a, (Finset.mem_filter.1 ha).2⟩
  · rintro ⟨a, ha⟩
    have h0 : 0 < (univ.filter fun a => nu a < c ∧ c ≤ mu a).card :=
      Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    omega
end Formalism.MainNotions.G.Joints
