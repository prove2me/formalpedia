-- Prove2me | Theorems.hex_27.hex_c0.Thm_NUS_CompressionState_exists_unitGraph_neighbor_at
-- name    : NUS.CompressionState.exists_unitGraph_neighbor_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:19:17.433759+00:00
-- url     : https://prove2.me/theorems/27c0d830-6bb3-5d86-8adf-b5491afab9c8
-- title:
--   Compression State: exists unit Graph neighbor at
-- statement:
--   If a bounded unit row has coefficient `1` at a specified live coordinate, the
--   corresponding unit-graph edge is incident with that coordinate.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2226-L2285
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2226-L2285

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_unitGraph_neighbor_at {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {R : ℤ} (r : Fin n → ℤ)
    (hr : r ∈ S.colLat P)
    (hR : (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R)
    (i : V)
    (hu : IsUnitRelation
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)))
    (hi : st.basis.repr (Submodule.Quotient.mk r) (Sum.inr i) = 1) :
    ∃ y : Option V, (st.unitGraph R).Adj (some i) y := by sorry
