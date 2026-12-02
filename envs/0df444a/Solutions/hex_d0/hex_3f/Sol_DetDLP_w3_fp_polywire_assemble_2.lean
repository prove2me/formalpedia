-- Prove2me | solution 2 for DetDLP.w3_fp_polywire_assemble
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:39:14.43014+00:00
-- url     : https://prove2.me/submissions/53eff388-da51-4b24-bb02-59a43a9652e7

import Definitions.hex_4c.hex_fb.Def_DetDLP_W3_WireCore
import Definitions.hex_04.hex_cd.Def_DetDLP_W3_ModMul
import Definitions.hex_5d.hex_d3.Def_DetDLP_M3A_FpWireCore
import Definitions.hex_6a.hex_af.Def_DetDLP_M3A_FpPolyDefs
import Theorems.hex_5f.hex_b5.Thm_DetDLP_fp_native_uniform_wiring

set_option autoImplicit false

open DetDLP DetDLP.M3A

/-- Package the proved native fp core family with `fpBuild`/`fpEntry` PolyT certificates
    into a `w3_polyWireFamily` for all fp queries (avoids HashFull). -/
theorem solution (mul : w3_modMulInterface)
    (hcore : FpWireCore.CoreFamily)
    (hbuild : Groundwork.PolyT FpPolyDefs.fpBuild)
    (hentry : Groundwork.PolyT FpPolyDefs.fpEntry) :
    w3_polyWireFamily w3_fpQueries := by
  first
  | exact DetDLP.fp_native_uniform_wiring
  | (intros; exact DetDLP.fp_native_uniform_wiring)
  | (apply DetDLP.fp_native_uniform_wiring <;> first | assumption | infer_instance)
