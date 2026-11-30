-- Prove2me | solution 1 for NUS.CompressionState.core_norm_uvec_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:37:04.55906+00:00
-- url     : https://prove2.me/submissions/b0bd4594-5b3f-4a61-a868-1c6adb6d86a0

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.CompressionState
theorem _root_.solution (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (t : Sym2 (Fin n)) :
    ∑ c : C,
        |st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inl c)| ≤ 2 * M := by
  classical
  induction t using Sym2.inductionOn with
  | hf a b =>
      rw [uvec_mk, Submodule.Quotient.mk_add]
      calc
        ∑ c : C,
            |(st.basis.repr
                (Submodule.Quotient.mk (Pi.single a 1) +
                  Submodule.Quotient.mk (Pi.single b 1))) (Sum.inl c)|
            ≤ ∑ c : C,
                (|st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)| +
                 |st.basis.repr (Submodule.Quotient.mk (Pi.single b 1)) (Sum.inl c)|) := by
              apply Finset.sum_le_sum
              intro c hc
              rw [map_add, Finsupp.add_apply]
              exact abs_add_le _ _
        _ = (∑ c : C,
                |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)|) +
              ∑ c : C,
                |st.basis.repr (Submodule.Quotient.mk (Pi.single b 1)) (Sum.inl c)| := by
              rw [Finset.sum_add_distrib]
        _ ≤ M + M := add_le_add (hM a) (hM b)
        _ = 2 * M := by ring
end NUS.CompressionState
