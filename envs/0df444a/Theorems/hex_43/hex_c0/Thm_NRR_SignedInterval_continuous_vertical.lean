-- Prove2me | Theorems.hex_43.hex_c0.Thm_NRR_SignedInterval_continuous_vertical
-- name    : NRR.SignedInterval.continuous_vertical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:50:01.403557+00:00
-- url     : https://prove2.me/theorems/43c0431d-6ecf-505f-b407-382d7a8f8b74
-- title:
--   Signed Interval: continuous vertical
-- statement:
--   The vertical embedding is continuous.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L87-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L87-L89

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.continuous_vertical {X : Type*} [TopologicalSpace X] (x : X) :
    Continuous (vertical X x) := by sorry
