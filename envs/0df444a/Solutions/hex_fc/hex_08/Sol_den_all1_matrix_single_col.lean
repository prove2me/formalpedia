-- Prove2me | solution 1 for den_all1_matrix_single_col
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:10:33.208679+00:00
-- url     : https://prove2.me/submissions/a1adf43b-a0e1-444b-ae3d-08636124f884

module
public import Definitions.hex_1f.hex_51.Def_ScoutForbiddenMatrixContainment
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Definitions.hex_6c.hex_9a.Def_ForbiddenMatrix_ExtremalFunction
public import Theorems.hex_55.hex_0a.Thm_density_mono
public import Theorems.hex_e6.hex_95.Thm_ex_zero
public import Theorems.hex_aa.hex_f0.Thm_card_rectPtSet
public import Theorems.hex_91.hex_57.Thm_card_rectPtsetSubsetMatrix
public import Theorems.hex_e7.hex_68.Thm_den_all1_matrix_column_interval
public import Theorems.hex_52.hex_38.Thm_contains_of_isEmpty
attribute [local simp] contains_of_isEmpty


attribute [local gcongr] density_mono
attribute [local simp] ex_zero
attribute [local simp] card_rectPtSet
attribute [local simp] card_rectPtsetSubsetMatrix

set_option autoImplicit true
@[expose] public section
public section
open Finset
variable {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ] {m n : ℕ}
  {P : α → β → Prop}
theorem _root_.solution {n : ℕ} (x : Fin n) :
    let M (_ j : Fin n) : Prop := j = x
    density M = n := by
  extract_lets M
  have := den_all1_matrix_column_interval x x
  simp only [density, Icc_self, mem_singleton, Prod.mk.eta, mem_product, mem_univ, mem_filter,
    true_and, add_tsub_cancel_left, mul_one] at this
  simp only [density, M]
  convert this
  aesop
