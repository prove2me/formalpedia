-- Prove2me | Theorems.hex_3c.hex_be.Thm_NRR_connected_univ_not_open_separation
-- name    : NRR.connected_univ_not_open_separation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:43.709571+00:00
-- url     : https://prove2.me/theorems/3cbedd77-41e1-5886-a8a2-9214dd653fdc
-- title:
--   NRR: connected univ not open separation
-- statement:
--   A connected space cannot be covered by two disjoint nonempty open sets.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L20-L32
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L20-L32

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
set_option autoImplicit true
open NRR

theorem NRR.connected_univ_not_open_separation
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    {L U : Set Y}
    (hL : IsOpen L) (hU : IsOpen U)
    (hdisj : Disjoint L U) (hcover : L ∪ U = Set.univ)
    {l u : Y} (hl : l ∈ L) (hu : u ∈ U) :
    False := by sorry
