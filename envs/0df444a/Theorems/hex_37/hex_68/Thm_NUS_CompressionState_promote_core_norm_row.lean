-- Prove2me | Theorems.hex_37.hex_68.Thm_NUS_CompressionState_promote_core_norm_row
-- name    : NUS.CompressionState.promote_core_norm_row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:24:28.30055+00:00
-- url     : https://prove2.me/theorems/376822d0-7c20-5ac7-ba54-9cf9cee83e4e
-- title:
--   Compression State: promote core norm row
-- statement:
--   Promotion splits the old live coordinates into new core and surviving live
--   coordinates, so the promoted core norm is the old core norm plus precisely the
--   absolute coefficients of the promoted labels.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L979-L989
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L979-L989

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.promote_core_norm_row {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) (r : Fin n → ℤ) :
    (∑ c : Sum C {v : V // v ∈ T},
        |(st.promote T).basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) =
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) +
        ∑ v : {v : V // v ∈ T},
          |st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v.1)| := by sorry
