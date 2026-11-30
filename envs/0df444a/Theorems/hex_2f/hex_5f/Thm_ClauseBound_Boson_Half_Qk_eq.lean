-- Prove2me | Theorems.hex_2f.hex_5f.Thm_ClauseBound_Boson_Half_Qk_eq
-- name    : ClauseBound.Boson.Half.Qk_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:38:29.721968+00:00
-- url     : https://prove2.me/theorems/2f5f5ef5-9bcc-4e3a-83cf-cace000921e5
-- title:
--   Half: Qk eq
-- statement:
--   Q_s, with the products of matrices written out.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Boson/Half.lean#L69-L76
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Boson/Half.lean#L69-L76

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_13.hex_45.Def_ClauseBound_Boson_Dual
import Definitions.hex_c2.hex_dd.Def_ClauseBound_Boson_Defs2
import Definitions.hex_6a.hex_79.Def_ClauseBound_Boson_WickPlus
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_62.hex_2b.Def_ClauseBound_Boson_Scalars
import Definitions.hex_44.hex_08.Def_ClauseBound_Boson_Defs
import Definitions.hex_fa.hex_d5.Def_ClauseBound_Boson_Size
import Definitions.hex_cb.hex_b2.Def_ClauseBound_Boson_HalfSum
import Definitions.hex_3e.hex_58.Def_ClauseBound_Rec_Number
import Definitions.hex_36.hex_b4.Def_ClauseBound_Boson_Half
import Theorems.hex_f9.hex_70.Thm_ClauseBound_Boson_HalfSum_coe_lst
import Theorems.hex_f8.hex_30.Thm_ClauseBound_Boson_HalfSum_pos_lst
import Theorems.hex_1c.hex_84.Thm_ClauseBound_Boson_HalfSum_sum_lst
import Theorems.hex_af.hex_39.Thm_ClauseBound_Boson_HalfSum_zero_notMem_parts

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Boson
open Finset
open ClauseBound.Boson.Half
open HalfSum (coe_lst sum_lst pos_lst zero_notMem_parts)

theorem ClauseBound.Boson.Half.Qk_eq (A : FA) (b : List ℕ) (s : ℤ) (π σ : Multiset ℕ) :
    Qk A b s π σ = ∑ i ∈ range (2 * b.sum + 1), ∑ τ ∈ Pz (σ.sum + (b.sum - s - i)),
      fL A b.sum i (fun L => op L (s - b.sum + i) π τ) * op b (b.sum - s - i) τ σ := by sorry
