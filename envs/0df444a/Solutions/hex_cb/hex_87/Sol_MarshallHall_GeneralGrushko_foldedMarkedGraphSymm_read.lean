-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldedMarkedGraphSymm_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:37.458534+00:00
-- url     : https://prove2.me/submissions/79737d66-cf67-4991-aba4-418da69f7b73

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_4c.hex_5b.Thm_MarshallHall_GeneralGrushko_foldSymmMapPath_read
import Theorems.hex_41.hex_e5.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_map_of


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
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hread : M.labeling.symmPathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹) :
    (@MarkedBinaryGraph.read n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraphSymm M e₀ ha q hq)) = M.read := by
  funext i
  change (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling M.labeling e₀) _ _
      (foldSymmMapPath e₀ ha q hq
        ((@Quiver.Symmetrify.of V qV).mapPath (M.loops i)))) =
    M.labeling.pathRead (M.loops i)
  calc
    _ = M.labeling.symmPathRead
        ((@Quiver.Symmetrify.of V qV).mapPath (M.loops i)) :=
      foldSymmMapPath_read M.labeling e₀ ha q hq hread
        ((@Quiver.Symmetrify.of V qV).mapPath (M.loops i))
    _ = M.labeling.pathRead (M.loops i) :=
      M.labeling.symmPathRead_map_of (M.loops i)
end MarshallHall.GeneralGrushko
