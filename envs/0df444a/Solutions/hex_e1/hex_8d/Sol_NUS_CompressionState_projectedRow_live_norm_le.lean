-- Prove2me | solution 1 for NUS.CompressionState.projectedRow_live_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:51:38.770097+00:00
-- url     : https://prove2.me/submissions/4b2ac93b-c5d6-4202-b25c-9940598a09bd

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_68.hex_2a.Thm_NUS_CompressionState_live_norm_uvec_le

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.CompressionState
theorem _root_.solution (st : CompressionState S P C V)
    (t : Sym2 (Fin n)) :
    ∑ v : V, |st.projectedRow t (Sum.inr v)| ≤ 4 := by
  classical
  change ∑ v : V,
      |st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inr v)| ≤ 4
  rw [MinimalNUS.rho, Submodule.Quotient.mk_sub]
  calc
    ∑ v : V,
        |(st.basis.repr
          (Submodule.Quotient.mk (uvec t) - Submodule.Quotient.mk (uvec (P.μ t))))
            (Sum.inr v)|
      ≤ ∑ v : V,
          (|st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inr v)| +
           |st.basis.repr (Submodule.Quotient.mk (uvec (P.μ t))) (Sum.inr v)|) := by
        apply Finset.sum_le_sum
        intro v hv
        rw [map_sub, Finsupp.sub_apply]
        exact abs_sub _ _
    _ = (∑ v : V,
          |st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inr v)|) +
        ∑ v : V,
          |st.basis.repr (Submodule.Quotient.mk (uvec (P.μ t))) (Sum.inr v)| := by
        rw [Finset.sum_add_distrib]
    _ ≤ 2 + 2 := add_le_add (st.live_norm_uvec_le t) (st.live_norm_uvec_le (P.μ t))
    _ = 4 := by norm_num
end NUS.CompressionState
