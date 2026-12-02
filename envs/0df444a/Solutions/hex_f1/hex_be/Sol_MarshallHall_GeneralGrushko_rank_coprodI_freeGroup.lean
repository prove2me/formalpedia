-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rank_coprodI_freeGroup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:57:32.732053+00:00
-- url     : https://prove2.me/submissions/9387fa93-d64d-4bc0-bacc-a193ee1ac7fd

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
import Theorems.hex_c1.hex_3e.Thm_MarshallHall_rank_freeGroup_finite
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {ι : Type*} [Fintype ι] (α : ι → Type*)
    [∀ i, Fintype (α i)] :
    Group.rank (Monoid.CoprodI (fun i => FreeGroup (α i))) =
      ∑ i, Fintype.card (α i) := by
  rw [Group.rank_congr (coprodIFreeGroupEquiv α)]
  rw [rank_freeGroup_finite]
  simp
end MarshallHall.GeneralGrushko
