-- Prove2me | solution 1 for Fig8C.cert_point_2
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:13.661384+00:00
-- url     : https://prove2.me/submissions/d91c1bd9-695d-44e2-a461-92b75f7891b9

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd (fun _ => true) 100 Ph1 = some Ppt1 := by decide +kernel
