-- Prove2me | Theorems.hex_1c.hex_09.Thm_P2M_DirectedMap_Dihomotopy_hcomp__apply_630b54ac2032
-- name    : P2M_DirectedMap_Dihomotopy_hcomp__apply_630b54ac2032
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:28:34.519833+00:00
-- url     : https://prove2.me/theorems/1c095d46-374d-59bd-9dd8-9931e7d3c5ae
-- title:
--   P2 M Directed Map Dihomotopy hcomp  apply 630b54ac2032: P2 M Directed Map Dihomotopy hcomp  apply 630b54ac2032
-- statement:
--   The P2 M Directed Map Dihomotopy hcomp  apply 630b54ac2032 construction uses the P2 M Directed Map Dihomotopy hcomp  apply 630b54ac2032 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_flip.lean#L120-L133
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_flip.lean#L120-L133

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
set_option autoImplicit true
universe u v
open DirectedSpace DirectedUnitInterval unitIAux DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)}
variable {x₀ x₁ x₂ y₀ y₁ y₂ : X}
variable {p₀ : Dipath x₀ x₁} {p₁ : Dipath x₁ x₂} {q₀ : Dipath y₀ y₁} {q₁ : Dipath y₁ y₂}

theorem P2M_DirectedMap_Dihomotopy_hcomp__apply_630b54ac2032 (F : Dihomotopy p₀.toDirectedMap q₀.toDirectedMap) (G : Dihomotopy p₁.toDirectedMap q₁.toDirectedMap)
  (h : (F.eval_at_right 1).toDirectedMap = (G.eval_at_right 0).toDirectedMap) (t₁ t₂ : I) :
    (hcomp' F G h) (t₁, t₂) =
    if h : (t₂ : ℝ) ≤ 1/2 then
      F.eval_at_left t₁ ⟨2 * t₂, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t₂.2.1, h⟩⟩
    else
      G.eval_at_left t₁ ⟨2 * t₂ - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t₂.2.2⟩⟩ := by sorry

alias «DirectedMap».«Dihomotopy».«hcomp'_apply» := P2M_DirectedMap_Dihomotopy_hcomp__apply_630b54ac2032
