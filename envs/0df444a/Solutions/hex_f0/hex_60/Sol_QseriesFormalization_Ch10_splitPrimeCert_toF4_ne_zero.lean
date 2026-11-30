-- Prove2me | solution 1 for QseriesFormalization.Ch10.splitPrimeCert_toF4_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:52:33.474585+00:00
-- url     : https://prove2.me/submissions/b06ee007-9f74-4bd8-90d1-ec69938f222e

import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Mathlib.Data.ZMod.Basic
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution {p : Nat} (c : SplitPrimeCert p) :
    toF4 c.π ≠ (0, 0) :=
  c.hmod2
end QseriesFormalization.Ch10
