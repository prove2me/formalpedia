-- Prove2me | solution 2 for Width3Beyond3Tenths.thm37_s5_box_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:30:29.983159+00:00
-- url     : https://prove2.me/submissions/501befe1-ca46-4d24-98bf-a226a775216b

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution : (qtreeLeaves s5Tree).length = 25 := by rfl
