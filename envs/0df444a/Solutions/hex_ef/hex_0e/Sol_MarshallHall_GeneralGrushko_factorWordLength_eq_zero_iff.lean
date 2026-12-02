-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:58:18.952345+00:00
-- url     : https://prove2.me/submissions/383ad625-bcb3-4984-b35a-308a69ed7e61

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_6e.hex_d3.Thm_MarshallHall_GeneralGrushko_factorWordLength_spec
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one

set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {x : G ∗ H} :
    factorWordLength x = 0 ↔ x = 1 := by
  classical
  constructor
  · intro hx
    obtain ⟨u, hu, hux⟩ := factorWordLength_spec x
    have hu0 : u = [] := by
      cases u with
      | nil => rfl
      | cons a u => simp_all
    rw [hu0] at hux
    simpa [factorWordProd] using hux.symm
  · rintro rfl
    exact factorWordLength_one
end MarshallHall.GeneralGrushko
