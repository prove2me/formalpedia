-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.exists_null_nonloop_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:05.885125+00:00
-- url     : https://prove2.me/submissions/c4f9889d-6e00-4f2f-836a-f0aa436d6d24

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_a7.hex_85.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_exists_null_path

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
namespace MarshallHall.GeneralGrushko.MarkedBinaryGraph
theorem _root_.solution [Fintype V] (hgen : M.IsGenerating)
    (hconn : M.WeaklyConnected) (hcard : 1 < Fintype.card V) :
    ∃ v : V, v ≠ M.base ∧
      ∃ p : @Path (Symmetrify V) _ M.base v,
        M.labeling.symmPathRead p = 1 := by
  have hex : ∃ v : V, v ≠ M.base := by
    by_contra h
    have hall : ∀ v : V, v = M.base := by
      intro v
      by_contra hv
      exact h ⟨v, hv⟩
    letI : Subsingleton V := ⟨fun x y => (hall x).trans (hall y).symm⟩
    have hle : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨v, hv⟩ := hex
  obtain ⟨p⟩ := hconn v
  exact ⟨v, hv, exists_null_path M hgen ⟨p⟩ |>.choose,
    (exists_null_path M hgen ⟨p⟩).choose_spec⟩
end MarshallHall.GeneralGrushko.MarkedBinaryGraph
