-- Prove2me | Theorems.hex_17.hex_01.Thm_AppHalfPieces_zDvd
-- name    : AppHalfPieces.zDvd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:45:24.410576+00:00
-- url     : https://prove2.me/theorems/1701e389-25ff-46c0-a284-324d77989929
-- title:
--   App Half Pieces: z Dvd
-- statement:
--   Appendix B: h!/z_μ is an integer.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Main.lean#L70-L71
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Main.lean#L70-L71

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_ac.hex_90.Def_GeneralPieces_Ring_Basic
import Definitions.hex_1c.hex_e1.Def_ClauseBound_Part_Bounds
import Definitions.hex_ee.hex_0b.Def_GeneralPieces_Ring_OpFacts
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_93.hex_5e.Def_GeneralPieces_Series_Deriv
import Definitions.hex_4e.hex_a0.Def_GeneralPieces_GenF_Main
import Definitions.hex_9c.hex_e7.Def_GeneralPieces_Ring_LemmaQ
import Definitions.hex_86.hex_22.Def_GeneralPieces_Series_LemmaQ
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
import Definitions.hex_ac.hex_88.Def_GeneralPieces_Ring_Dual
import Definitions.hex_01.hex_2f.Def_GeneralPieces_Ring_Lex
import Definitions.hex_da.hex_3f.Def_GeneralPieces_Ring_Pieces
import Definitions.hex_5c.hex_51.Def_GeneralPieces_Ring_ThmHalfPieces
import Definitions.hex_f1.hex_d3.Def_GeneralPieces_DefGenPieces_ToPure
import Definitions.hex_34.hex_aa.Def_GeneralPieces_DefGenPieces_MayAssume
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_20.hex_e6.Def_GeneralPieces_Group_Calls
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_d9.hex_6d.Def_GeneralPieces_Half_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Theorems.hex_a4.hex_72.Thm_GeneralPieces_Dual_zDvd

set_option autoImplicit false
section
section
open AppHalfPieces

theorem AppHalfPieces.zDvd : ZDvd := by sorry
