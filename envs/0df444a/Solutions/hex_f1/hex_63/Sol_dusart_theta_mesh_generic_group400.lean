-- Prove2me | solution 1 for dusart_theta_mesh_generic_group400
-- status  : ACCEPTED   (prove)
-- author  : @abcdefg
-- created : 2026-10-17T01:59:42.086332+00:00
-- url     : https://prove2.me/submissions/051ed7b7-1f8b-4e24-9c84-acce2d8d3b6a

import Definitions.hex_e9.hex_33.Def_dusart_mesh_upper_group400
theorem solution : DusartNumeric.GenericSpec 5099610368 5116387584 5099525408083713 5116316926602358 := DusartFinitePlain.g400
