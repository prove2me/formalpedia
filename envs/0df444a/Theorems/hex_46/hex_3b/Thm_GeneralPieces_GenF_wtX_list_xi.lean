-- Prove2me | Theorems.hex_46.hex_3b.Thm_GeneralPieces_GenF_wtX_list_xi
-- name    : GeneralPieces.GenF.wtX_list_xi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:13:33.37464+00:00
-- url     : https://prove2.me/theorems/463ba9cf-cec4-409e-91c7-c3493fb2b5df
-- title:
--   Gen F: wt X list xi
-- statement:
--   The Gen F construction uses the wt X list xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Kappa.lean#L53-L53
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Kappa.lean#L53-L53

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a6.hex_ac.Def_GeneralPieces_GenF_Defs
import Definitions.hex_2c.hex_11.Def_GeneralPieces_GenF_Exp
import Definitions.hex_a5.hex_ec.Def_GeneralPieces_GenF_Kappa
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson MvPowerSeries Finset

theorem GeneralPieces.GenF.wtX_list_xi (rd : Bool) (a : List ℕ) : wtX (a.map fun n => Finsupp.single (xi rd n) 1).sum = a.sum := by sorry
