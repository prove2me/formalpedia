-- Prove2me | solution 1 for DirectedMap.Dihomotopy.sph_subrectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:20.444352+00:00
-- url     : https://prove2.me/submissions/48a7e601-99ff-48fd-a874-0092d58c5b7a

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_9d.hex_7f.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__4442c76220c9
import Theorems.hex_4f.hex_a9.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__2ec92fe27907
import Theorems.hex_e8.hex_41.Thm_SplitDihomotopy_sph_apply


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {f g : D(I, X)} {F : Dihomotopy f g} {n m i j : ℕ} (hi : i < n.succ) (hj : j < m.succ) :
    (SplitDihomotopy.SecondPartHorizontallyDihomotopy F (Fraction.ofPos (Nat.succ_pos m.succ))) ''
      (UnitSubrectangle hi hj) ⊆ F '' (UnitSubrectangle hi (Nat.succ_lt_succ hj)) := by
  rintro z ⟨⟨t₀, t₁⟩, ⟨tI, ht⟩⟩
  rw [SplitDihomotopy.sph_apply] at ht
  show ∃ a, a ∈ UnitSubrectangle hi _ ∧ F a = z
  refine' ⟨_, _, ht⟩
  constructor
  · exact tI.1
  · constructor
    · exact spv_aux₁ hj tI.2.1
    · exact spv_aux₂ hj tI.2.2
end DirectedMap.Dihomotopy
