-- Prove2me | Theorems.hex_3a.hex_c4.Thm_SingleBitPieces_Level_Presents_size_int_le
-- name    : SingleBitPieces.Level.Presents.size_int_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:57:42.589262+00:00
-- url     : https://prove2.me/theorems/3ac41c43-4d65-45cb-9837-e7cab5eea91c
-- title:
--   Presents: size int le
-- statement:
--   A number with at most b bits.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/SingleBitPieces/Level/Presents.lean#L89-L96
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/SingleBitPieces/Level/Presents.lean#L89-L96

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_6f.Def_Paper_SecCrossing_Crossing
import Definitions.hex_fc.hex_15.Def_PaddedDescent_F_Fuel
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_92.hex_bc.Def_SingleBitPieces_SecNetworks_LemGrouping
import Definitions.hex_73.hex_1d.Def_Paper_SecLevel_Recursion
import Definitions.hex_91.hex_61.Def_ClauseBound_Alg_Grid
import Mathlib.Tactic
import Definitions.hex_f7.hex_34.Def_SingleBitPieces_Level_Presents
set_option autoImplicit false
section
section
open SingleBitPieces SingleBitPieces.Level
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Stepped
open SingleBitPieces.Level.Presents

theorem SingleBitPieces.Level.Presents.size_int_le {v : ℤ} {b : ℕ} (h : |v| ≤ 2 ^ b) : size v ≤ b + 2 := by sorry
