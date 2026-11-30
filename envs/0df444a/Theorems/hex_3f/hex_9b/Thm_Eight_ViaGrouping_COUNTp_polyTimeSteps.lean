-- Prove2me | Theorems.hex_3f.hex_9b.Thm_Eight_ViaGrouping_COUNTp_polyTimeSteps
-- name    : Eight.ViaGrouping.COUNTp_polyTimeSteps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:23:41.256234+00:00
-- url     : https://prove2.me/theorems/3f9b731e-ef4c-43e5-adf2-2fae4e9464b3
-- title:
--   Via Grouping: COUNTp poly Time Steps
-- statement:
--   The steps of COUNT, at the level ℓ, are polynomial time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/ViaGrouping/Alg.lean#L87-L87
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/ViaGrouping/Alg.lean#L87-L87

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2e.hex_3e.Def_Eight_ViaGrouping_AlgDefs
import Definitions.hex_22.hex_19.Def_Eight_ViaGrouping_LemGrouping
import Definitions.hex_d8.hex_64.Def_Eight_ViaGrouping_LevelEnd
import Definitions.hex_d2.hex_23.Def_Eight_ViaGrouping_GridPsi
import Definitions.hex_1b.hex_54.Def_Eight_ViaGrouping_Count
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Groundwork Groundwork.Prog Paper Eight.SecNetworks Eight.Level

theorem Eight.ViaGrouping.COUNTp_polyTimeSteps (ℓ : ℕ) : PolyTimeSteps (COUNTp ℓ) := by sorry
