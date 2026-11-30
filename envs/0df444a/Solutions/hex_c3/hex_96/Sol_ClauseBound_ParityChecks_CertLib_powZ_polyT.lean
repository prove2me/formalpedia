-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertLib.powZ_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:59:47.652205+00:00
-- url     : https://prove2.me/submissions/b3fb1cb6-2a9c-4a6c-a5a2-e2b6b1852dcc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_90.Def_ClauseBound_ParityChecks_RunDefs
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_2e.hex_da.Thm_PaddedDescent_F_prodL_eq
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertLib
open Groundwork PaddedDescent.F
variable {α : Type} [Enc α]
namespace ClauseBound.ParityChecks.CertLib
theorem _root_.solution {b : α → ℤ} {k : α → ℕ} (hb : PolyT b) (hk : Unary k) : PolyT fun x => b x ^ k x :=
  (prodL_polyT (f := fun x _ => b x) hk (PolyT.comp hb PolyT.id'.fst)).congr fun x => by
    rw [prodL_eq, Finset.prod_const, Finset.card_range]
end ClauseBound.ParityChecks.CertLib
