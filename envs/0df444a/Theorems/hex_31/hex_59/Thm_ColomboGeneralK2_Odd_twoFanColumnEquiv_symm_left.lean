-- Prove2me | Theorems.hex_31.hex_59.Thm_ColomboGeneralK2_Odd_twoFanColumnEquiv_symm_left
-- name    : ColomboGeneralK2.Odd.twoFanColumnEquiv_symm_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:26.821608+00:00
-- url     : https://prove2.me/theorems/3159649c-641e-54ac-98f4-1e10b12df49c
-- title:
--   Odd: two Fan Column Equiv symm left
-- statement:
--   The two column enumerations agree on the left block.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L25-L27
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L25-L27

import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.twoFanColumnEquiv_symm_left {m : Nat} (j : Fin m) :
    (groupedColumnEquiv m).symm (twoFanColumnEquiv m (Sum.inl j)) = Sum.inl j := by sorry
