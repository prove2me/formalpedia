-- Prove2me | Theorems.hex_0a.hex_64.Thm_NRR_NiceMV_pullback_zeroSet
-- name    : NRR.NiceMV.pullback_zeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:55:15.533592+00:00
-- url     : https://prove2.me/theorems/0a64afe9-0844-5387-9f75-6b308d7f77a9
-- title:
--   Nice MV: pullback zero Set
-- statement:
--   The Nice MV construction uses the pullback zero Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L67-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L67-L72

import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
set_option autoImplicit true
open NRR
open NRR.NiceMV
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem NRR.NiceMV.pullback_zeroSet
    (φ : NiceMV X) (f : C(Y, X)) :
    (φ.pullback f).zeroSet =
      (fun z : Y × SignedInterval => (f z.1, z.2)) ⁻¹' φ.zeroSet := by sorry
