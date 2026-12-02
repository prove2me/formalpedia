-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.padSeparated_closure_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:48.589523+00:00
-- url     : https://prove2.me/submissions/bf7ee39f-8e05-472a-a3f0-80ef132306c5

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Theorems.hex_40.hex_f5.Thm_MarshallHall_GeneralGrushko_padSeparated_contains_original

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {m n : ℕ} (h : m ≤ n)
    (s : Fin m → Sum G H)
    (hs : Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤) :
    Subgroup.closure (Set.range
      (separatedMap ∘ padSeparated h s)) = ⊤ := by
  apply top_unique
  intro z hz
  have hle : Subgroup.closure (Set.range (separatedMap ∘ s)) ≤
      Subgroup.closure (Set.range (separatedMap ∘ padSeparated h s)) := by
    apply (Subgroup.closure_le _).mpr
    rintro y ⟨i, rfl⟩
    refine Subgroup.subset_closure ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, ?_⟩
    change separatedMap
      (padSeparated h s ⟨i.val, lt_of_lt_of_le i.isLt h⟩) =
      separatedMap (s i)
    rw [padSeparated_contains_original]
  exact hle ((hs ▸ hz))
end MarshallHall.GeneralGrushko
