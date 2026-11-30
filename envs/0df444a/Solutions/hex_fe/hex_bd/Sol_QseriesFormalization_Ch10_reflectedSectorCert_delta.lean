-- Prove2me | solution 1 for QseriesFormalization.Ch10.reflectedSectorCert_delta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:44:59.955532+00:00
-- url     : https://prove2.me/submissions/df4e7f4f-c253-4d98-9e05-8a626aa7ce2d

import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) (c : SectorCert x) :
    (reflectedSectorCert x c).δ = -c.δ - 1 := rfl
end QseriesFormalization.Ch10
