-- Prove2me | solution 1 for dusart_theta_mesh_generic_group242
-- status  : ACCEPTED   (prove)
-- author  : @abcdefg
-- created : 2026-10-17T01:40:25.111091+00:00
-- url     : https://prove2.me/submissions/cfd688cc-b751-46e5-a4dd-872621426ed9

import Definitions.hex_7e.hex_d6.Def_dusart_mesh_upper_group242
theorem solution : DusartNumeric.GenericSpec 2448810240 2465587456 2448758856213625 2465527084676260 := DusartFinitePlain.g242
