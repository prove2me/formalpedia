-- Prove2me | solution 1 for XClr.B.effs_clean_xclr
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T16:52:50.948883+00:00
-- url     : https://prove2.me/submissions/c7273bc8-195d-4d4d-94cb-e1cdaa4093f8

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000

section
-- module Solutions.XClr.B1K3
/-! # One kernel evaluation of the prefix (about 12 s per 78-step run): `effs_clean` -/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

theorem effs_clean_xclr_oai : (effs 78 (st k1)).all simpleB = true := by decide +kernel

end XClr.B
end

theorem solution : type_of% @XClr.B.effs_clean_xclr_oai := @XClr.B.effs_clean_xclr_oai
