-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_safe_or_reused_fold_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:22.64802+00:00
-- url     : https://prove2.me/submissions/a8b73fd1-51ae-4308-9d02-af0a47dc2bd2

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_9f.hex_49.Thm_MarshallHall_GeneralGrushko_foldSymmPathAvoid_or_occurrence
import Theorems.hex_46.hex_89.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_first_edge_comp


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hp : p.length ≠ 0) :
    ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b,
          p = e.toPath.comp q ∧
          (foldSymmPathAvoid (symmOrientedArrow e) q ∨
              SymmEdgeOccurrence (qV := qV) (symmOrientedArrow e) q) := by
  obtain ⟨c, e, q, hpq⟩ :=
    BinaryLabelling.exists_first_edge_comp (V := V) p hp
  rcases foldSymmPathAvoid_or_occurrence (qV := qV)
      (symmOrientedArrow e) q with hq | hq
  · exact ⟨c, e, q, hpq, Or.inl hq⟩
  · exact ⟨c, e, q, hpq, Or.inr hq⟩
end MarshallHall.GeneralGrushko
