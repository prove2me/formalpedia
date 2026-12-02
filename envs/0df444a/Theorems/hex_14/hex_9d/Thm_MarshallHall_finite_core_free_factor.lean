-- Prove2me | Theorems.hex_14.hex_9d.Thm_MarshallHall_finite_core_free_factor
-- name    : MarshallHall.finite_core_free_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:35.566114+00:00
-- url     : https://prove2.me/theorems/149dca4e-4ea3-5456-b880-9eda76512e9b
-- title:
--   Marshall Hall: finite core free factor
-- statement:
--   The Marshall Hall construction uses the finite core free factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Hall.lean#L17-L340
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Hall.lean#L17-L340

import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
import Definitions.hex_dc.hex_b7.Def_MarshallHall_Hall
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false

theorem MarshallHall.finite_core_free_factor
    (H : Subgroup (FreeGroup α))
    (A : Set (LeftCosetQuotient H)) [Fintype A]
    (base : A)
    (hbase : base.1 = Quotient.mk'' (1 : FreeGroup α))
    [MulAction (FreeGroup α) A]
    (S : Finset (FreeGroup α))
    (hS : Subgroup.closure (S : Set (FreeGroup α)) = H)
    (hS_core : ∀ s ∈ S, coreCondition A s.toWord)
    (word_action : ∀ (w : List (α × Bool)), coreCondition A w →
      ((FreeGroup.mk w : FreeGroup α) • base : A).1 =
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H))
    (reach : ∀ z : MulAction.orbit (FreeGroup α) base, ∃ w,
      coreCondition A w ∧
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) =
          (z.1 : A).1) :
    Nonempty (MarshallHallWitness H) := by sorry
