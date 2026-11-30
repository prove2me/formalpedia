-- Prove2me | solution 1 for Eight.lemPieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:54:25.747477+00:00
-- url     : https://prove2.me/submissions/0f294382-bdff-4331-89de-286d11d91613

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7c.hex_66.Def_Eight_SecCrossing_Identity
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Definitions.hex_6b.hex_50.Def_Eight_SecCrossing_PiecesAC
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Definitions.hex_a7.hex_33.Def_Eight_SecCrossing_Chunk
import Definitions.hex_7b.hex_a8.Def_Eight_SecCrossing_Fact
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
import Definitions.hex_d0.hex_38.Def_Eight_SecCrossing_LemPieces
import Theorems.hex_da.hex_ae.Thm_Eight_stFact
import Theorems.hex_0f.hex_45.Thm_Eight_a_abs
import Theorems.hex_a5.hex_24.Thm_Eight_a_sum
import Theorems.hex_83.hex_40.Thm_Eight_c_col
import Theorems.hex_f8.hex_e7.Thm_Eight_c_row
import Theorems.hex_80.hex_2c.Thm_Eight_c_sum
import Theorems.hex_22.hex_7b.Thm_Eight_crow_add_ccol_le
import Theorems.hex_3b.hex_6a.Thm_Eight_lemPieces_b_col
import Theorems.hex_d5.hex_f0.Thm_Eight_lemPieces_b_row
import Theorems.hex_b9.hex_30.Thm_Eight_signs


set_option autoImplicit false
section
section
open Eight
open Groundwork
namespace Eight
theorem _root_.solution : LemPieces :=
  ⟨a_sum signs, a_abs, lemPieces_b_row stFact, lemPieces_b_col stFact, c_row, c_col, fun _ _ _ hi => crow_add_ccol_le hi, c_sum⟩
end Eight
