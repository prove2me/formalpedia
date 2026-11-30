-- Prove2me | Theorems.hex_31.hex_eb.Thm_NUS_CompressionState_promote_projectedRow_core_norm_le_eight_mul
-- name    : NUS.CompressionState.promote_projectedRow_core_norm_le_eight_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:24:39.705464+00:00
-- url     : https://prove2.me/theorems/31ebc507-1d9a-5247-84fb-3bce412f9da0
-- title:
--   Compression State: promote projected Row core norm le eight mul
-- statement:
--   In the round invariant `M ≥ 1`, the preceding estimate is at most `8M`, and
--   hence comfortably within the paper's uniform `12M` budget for forest rows.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1023-L1032
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1023-L1032

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.promote_projectedRow_core_norm_le_eight_mul {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) {M : ℤ}
    (hM : st.CoreBound M) (hM1 : 1 ≤ M) (t : Sym2 (Fin n)) :
    ∑ c : Sum C {v : V // v ∈ T},
        |(st.promote T).basis.repr (Submodule.Quotient.mk (S.rho P t))
          (Sum.inl c)| ≤ 8 * M := by sorry
