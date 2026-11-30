-- Prove2me | solution 1 for Eight.SecCrossing_Cert.t_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T00:32:46.583382+00:00
-- url     : https://prove2.me/submissions/9ff7242c-e57b-4269-a8b4-08aa575207b7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e1.hex_af.Def_Eight_SecCrossing_PolyDefs
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
import Theorems.hex_a0.hex_53.Thm_Eight_SecCrossing_Cert_tOf_unary
import Theorems.hex_63.hex_a0.Thm_Eight_SecCrossing_Cert_lam_unary
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Eight
open Groundwork PaddedDescent.F ClauseBound.Alg SingleBitPieces.SecCrossing_PolyA
open Eight.SecCrossing_Cert
variable {α : Type} [Enc α]
namespace Eight.SecCrossing_Cert
theorem _root_.solution : Unary fun q : Arg => tOf q.2.2.1.length := tOf_unary lam_unary
end Eight.SecCrossing_Cert
