-- Prove2me | Theorems.hex_2f.hex_f3.Thm_MarshallHall_GeneralGrushko_exists_separated_generators_of_euler_bound
-- name    : MarshallHall.GeneralGrushko.exists_separated_generators_of_euler_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:00.727151+00:00
-- url     : https://prove2.me/theorems/2ff39854-92f3-530f-8fc5-98ccf9cbc632
-- title:
--   General Grushko: exists separated generators of euler bound
-- statement:
--   The General Grushko construction uses the exists separated generators of euler bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L278-L287
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L278-L287

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.exists_separated_generators_of_euler_bound {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hVcard : Fintype.card V = 1)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    ∃ s : Fin n → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by sorry
