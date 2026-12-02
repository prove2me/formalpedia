-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_safe_folded_marked_graph_of_geometrically_simple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:29.176398+00:00
-- url     : https://prove2.me/submissions/301f32cf-76eb-4cd1-b6e6-b75e4d2e0613

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_71.hex_45.Thm_MarshallHall_GeneralGrushko_foldSymmPathAvoid_of_geometricallySimple
import Theorems.hex_af.hex_7c.Thm_MarshallHall_GeneralGrushko_exists_safe_folded_marked_graph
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
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (hab : a ≠ b)
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hp : M.labeling.symmPathRead p = 1)
    (hsimple : GeometricallySimple (qV := qV) p)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected) :
    ∃ e₀ : AllArrow (V := V),
      ∃ ha : allArrowSource e₀ = a,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
          ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
          ((@Quiver.Symmetrify.of V qV).obj b),
          ∃ hq : foldSymmPathAvoid e₀ q,
            @MarkedBinaryGraph.IsGenerating n G H (foldVertex a b) _ _
                (foldQuiver e₀) (foldHasReverse e₀)
                (foldedMarkedGraphSymm M e₀ ha q hq) ∧
            @MarkedBinaryGraph.WeaklyConnected n G H (foldVertex a b) _ _
                (foldQuiver e₀) (foldHasReverse e₀)
                (foldedMarkedGraphSymm M e₀ ha q hq) ∧
            Fintype.card (foldVertex a b) < Fintype.card V := by
  have hp_len : p.length ≠ 0 := by
    intro hzero
    apply hab
    exact @Path.eq_of_length_zero (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) a b p hzero
  obtain ⟨c, e, q, hpq⟩ :=
    BinaryLabelling.exists_first_edge_comp (V := V) p hp_len
  have hqavoid : foldSymmPathAvoid (symmOrientedArrow e) q := by
    apply foldSymmPathAvoid_of_geometricallySimple e q
    rw [← hpq]
    exact hsimple
  exact exists_safe_folded_marked_graph M hab p hp
    ⟨c, e, q, hpq, hqavoid⟩ hgen hconn
end MarshallHall.GeneralGrushko
