-- Prove2me | Theorems.hex_1e.hex_1e.Thm_VariableBound_Fld_Cert_mulX_polyT
-- name    : VariableBound.Fld.Cert.mulX_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:14:49.041199+00:00
-- url     : https://prove2.me/theorems/1e1e4d85-e489-4fb9-8df2-81d35493295e
-- title:
--   Cert: mul X poly T
-- statement:
--   Multiplication by X is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Field/Cert.lean#L75-L76
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Field/Cert.lean#L75-L76

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d0.hex_83.Def_VariableBound_Field_Defs
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Mathlib.Data.List.Find
import Definitions.hex_e7.hex_a5.Def_VariableBound_Field_Cert
set_option autoImplicit false
section
section
open VariableBound VariableBound.Fld VariableBound.Fld.Cert
open Groundwork PaddedDescent.F ClauseBound.ParityChecks.CertLib
variable {α : Type} [Enc α]

theorem VariableBound.Fld.Cert.mulX_polyT {g w : α → List Bool} (hg : PolyT g) (hw : PolyT w) : PolyT fun c => mulX (g c) (w c) := by sorry
