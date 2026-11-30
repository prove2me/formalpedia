-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.two_list_coloring_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:34.93512+00:00
-- url     : https://prove2.me/submissions/87ed58a8-ad79-48b5-addd-bcf0de703ed3

import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_28.hex_f5.Def_KCF_Two_H

open Classical

open KColoringFaster.ListBootstrap in
theorem solution : DetPolyDecides encList (MaxListLE 2) ListColorable := Norm.two_detPoly
