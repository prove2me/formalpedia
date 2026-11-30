-- Prove2me | Theorems.hex_39.hex_ba.Thm_NRR_NiceMV_scale_zeroSet
-- name    : NRR.NiceMV.scale_zeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:22.220934+00:00
-- url     : https://prove2.me/theorems/39ba6446-01b4-50be-8c0b-9b3c8e69d377
-- title:
--   Nice MV: scale zero Set
-- statement:
--   The Nice MV construction uses the scale zero Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L115-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L115-L119

import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
set_option autoImplicit true
open NRR
open NRR.NiceMV
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem NRR.NiceMV.scale_zeroSet
    (φ : NiceMV X) (c : ℝ) (hc : 0 < c) :
    (φ.scale c hc).zeroSet = φ.zeroSet := by sorry
