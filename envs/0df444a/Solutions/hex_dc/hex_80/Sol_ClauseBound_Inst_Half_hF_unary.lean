-- Prove2me | solution 1 for ClauseBound.Inst.Half.hF_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:33:06.622523+00:00
-- url     : https://prove2.me/submissions/f2eb24ea-0a21-47df-82cc-1d54c53c1159

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_3e.Def_ClauseBound_Inst_HalfPart
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_99.hex_eb.Def_ClauseBound_Inst_CertHalfPart
import Theorems.hex_c5.hex_8e.Thm_ClauseBound_Inst_Half_hF_polyT
import Theorems.hex_bf.hex_ed.Thm_ClauseBound_Inst_Half_hF_le
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
import Theorems.hex_dd.hex_be.Thm_Groundwork_Unary_of_le
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.mul



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork PaddedDescent.F ClauseBound.Part Partitions
variable {α : Type} [Enc α]
namespace ClauseBound.Inst.Half
theorem _root_.solution (c₀ : ℕ) {lam : α → ℕ} (hl : Unary lam) : Unary fun x => hF c₀ (lam x) :=
  (((Unary.const c₀).mul (unary_pow_const hl 2)).add (Unary.const 2)).of_le (hF_polyT c₀ hl) fun x => hF_le c₀ (lam x)
end ClauseBound.Inst.Half
