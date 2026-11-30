-- Prove2me | solution 1 for NUS.DepartingSystem.row_sub_core_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:19:19.140432+00:00
-- url     : https://prove2.me/submissions/d38ffd53-d4d7-48a6-a5f4-f1222d7e658b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_10.hex_66.Thm_NUS_DepartingSystem_row_core_norm_le

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (D : DepartingSystem P st.blocks)
    (e e' : OrderedDistinct V) :
    ∑ c : C, |st.basis.repr
      (Submodule.Quotient.mk (D.row e - D.row e')) (Sum.inl c)| ≤ 8 * M := by
  classical
  rw [Submodule.Quotient.mk_sub, map_sub]
  calc
    ∑ c : C, |(st.basis.repr (Submodule.Quotient.mk (D.row e)) -
        st.basis.repr (Submodule.Quotient.mk (D.row e'))) (Sum.inl c)|
      ≤ ∑ c : C,
          (|st.basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inl c)| +
           |st.basis.repr (Submodule.Quotient.mk (D.row e')) (Sum.inl c)|) := by
        apply Finset.sum_le_sum
        intro c hc
        rw [Finsupp.sub_apply]
        exact abs_sub _ _
    _ = (∑ c : C,
          |st.basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inl c)|) +
        ∑ c : C,
          |st.basis.repr (Submodule.Quotient.mk (D.row e')) (Sum.inl c)| := by
        rw [Finset.sum_add_distrib]
    _ ≤ 4 * M + 4 * M := add_le_add (D.row_core_norm_le st hM e)
      (D.row_core_norm_le st hM e')
    _ = 8 * M := by ring
end NUS.DepartingSystem
