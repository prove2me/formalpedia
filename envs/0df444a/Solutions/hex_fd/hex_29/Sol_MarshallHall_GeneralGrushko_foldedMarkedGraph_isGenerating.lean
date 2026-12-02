-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldedMarkedGraph_isGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:12.692143+00:00
-- url     : https://prove2.me/submissions/67cdac43-0606-41cf-870c-16aeae43bcb3

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_54.hex_7b.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraph_read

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
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hread : M.labeling.pathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹)
    (hM : M.IsGenerating) :
    (@MarkedBinaryGraph.IsGenerating n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraph M e₀ ha q hq)) := by
  change Subgroup.closure (Set.range (@MarkedBinaryGraph.read n G H
    (foldVertex a b) _ _ (foldQuiver e₀) (foldHasReverse e₀)
    (foldedMarkedGraph M e₀ ha q hq))) = ⊤
  rw [foldedMarkedGraph_read M e₀ ha q hq hread]
  exact hM
end MarshallHall.GeneralGrushko
