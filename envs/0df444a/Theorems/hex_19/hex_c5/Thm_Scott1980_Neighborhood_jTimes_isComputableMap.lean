-- Prove2me | Theorems.hex_19.hex_c5.Thm_Scott1980_Neighborhood_jTimes_isComputableMap
-- name    : Scott1980.Neighborhood.jTimes_isComputableMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:37:56.710993+00:00
-- url     : https://prove2.me/theorems/19c59dd2-1a2e-5e8f-a4a0-2f16092e0459
-- title:
--   Neighborhood: j Times is Computable Map
-- statement:
--   The Neighborhood construction uses the j Times is Computable Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition89.lean#L118-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition89.lean#L118-L120

import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326

theorem Scott1980.Neighborhood.jTimes_isComputableMap :
    IsComputableMap UComputablePresentation prodUUPresentation jTimes := by sorry
