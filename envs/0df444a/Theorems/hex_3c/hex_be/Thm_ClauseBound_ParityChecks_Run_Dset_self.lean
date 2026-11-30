-- Prove2me | Theorems.hex_3c.hex_be.Thm_ClauseBound_ParityChecks_Run_Dset_self
-- name    : ClauseBound.ParityChecks.Run.Dset_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:04:39.945058+00:00
-- url     : https://prove2.me/theorems/3cbeea7a-c74e-4279-9db2-799bb6d38731
-- title:
--   Run: Dset self
-- statement:
--   The Run construction uses the Dset self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/Run.lean#L74-L75
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/Run.lean#L74-L75

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e4.hex_9f.Def_ClauseBound_ParityChecks_Num
import Definitions.hex_99.hex_72.Def_ClauseBound_ParityChecks_Congr
import Definitions.hex_b0.hex_4a.Def_ClauseBound_ParityChecks_Run
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks
open Finset _root_.ParityChecks
variable {X : Type} [Fintype X] (q : Par) (V : X → Finset (Fin q.m)) (orcA : List Chk → ℤ) (orcB : List Chk → Chk → ℕ → ℕ → ℤ)
open ClauseBound.ParityChecks.Run
variable {q}

theorem ClauseBound.ParityChecks.Run.Dset_self : Dset q.m q.m = ∅ := by sorry
