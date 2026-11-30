-- Prove2me | solution 1 for Eight.stPoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:01:02.086347+00:00
-- url     : https://prove2.me/submissions/cc13949f-7f9d-4a6b-b1fa-da469fa2d410

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e1.hex_af.Def_Eight_SecCrossing_PolyDefs
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
import Theorems.hex_bb.hex_14.Thm_Eight_SecCrossing_Cert_aMul_polyT
import Theorems.hex_cd.hex_2b.Thm_Eight_SecCrossing_Cert_fTop_polyT
import Theorems.hex_d6.hex_ab.Thm_Eight_SecCrossing_Cert_fBot_polyT

set_option autoImplicit false
section
section
open Eight
open Groundwork PaddedDescent.F ClauseBound.Alg SingleBitPieces.SecCrossing_PolyA
open SecCrossing_Cert
namespace Eight
theorem _root_.solution : StPoly := ⟨aMul_polyT, fTop_polyT, fBot_polyT⟩
end Eight
