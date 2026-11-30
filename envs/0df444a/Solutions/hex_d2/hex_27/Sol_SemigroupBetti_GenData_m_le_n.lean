-- Prove2me | solution 1 for SemigroupBetti.GenData.m_le_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:30:28.138516+00:00
-- url     : https://prove2.me/submissions/58dbf8b6-b0ca-45ec-b797-f7e0d6efc8e9

module
public import Mathlib
public import Definitions.hex_3d.hex_80.Def_SemigroupBetti_Defs
public import Theorems.hex_5e.hex_7b.Thm_SemigroupBetti_mem_supp
public import Theorems.hex_3c.hex_10.Thm_SemigroupBetti_GenData_n_zero
public import Theorems.hex_0c.hex_6f.Thm_SemigroupBetti_GenData_n_one
public import Theorems.hex_16.hex_3a.Thm_SemigroupBetti_GenData_n_two
public import Theorems.hex_51.hex_c6.Thm_SemigroupBetti_GenData_n_three
public import Theorems.hex_fa.hex_d5.Thm_SemigroupBetti_GenData_n_mono
attribute [local simp] SemigroupBetti.mem_supp
attribute [local simp] SemigroupBetti.GenData.n_zero
attribute [local simp] SemigroupBetti.GenData.n_one
attribute [local simp] SemigroupBetti.GenData.n_two
attribute [local simp] SemigroupBetti.GenData.n_three

set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset
open SemigroupBetti.GenData
variable (G : GenData)
namespace SemigroupBetti.GenData
theorem _root_.solution (i : Fin 4) : G.m ≤ G.n i := by
  have := G.n_mono (Fin.zero_le i); simpa using this
end SemigroupBetti.GenData
