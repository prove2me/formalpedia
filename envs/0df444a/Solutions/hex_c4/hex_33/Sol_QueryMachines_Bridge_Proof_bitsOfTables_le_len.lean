-- Prove2me | solution 1 for QueryMachines.Bridge.Proof.bitsOfTables_le_len
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:56:55.614125+00:00
-- url     : https://prove2.me/submissions/546ade14-830a-4849-b948-8511b9d49a82

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_a2.Def_CountedToPadded_Defs
import Definitions.hex_19.hex_0b.Def_ToTuring_Poly_IsPoly
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_48.hex_f3.Def_CountedToPadded_Tables
import Theorems.hex_27.hex_85.Thm_QueryMachines_Bridge_Proof_foldr_max_le
import Theorems.hex_04.hex_5d.Thm_Groundwork_Prog_NetE_foldr_max_le
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_9f.hex_4a.Thm_Groundwork_len_le_of_mem
import Theorems.hex_62.hex_55.Thm_Groundwork_two_le_len_list


set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge QueryMachines.Bridge.Proof
open Groundwork Groundwork.Prog Groundwork.PolyT PaddedDescent.F ClauseBound.Alg Printed
namespace QueryMachines.Bridge.Proof
theorem _root_.solution (T : Tab) : bitsOfTables T ≤ len T := by
  refine foldr_max_le ((by norm_num : 1 ≤ 2).trans (two_le_len_list T)) fun s hs => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hs
  obtain ⟨r, hr, hzr⟩ := List.mem_flatten.1 hz
  have h1 := len_le_of_mem hzr
  have h2 := len_le_of_mem hr
  rw [len_int] at h1
  omega
end QueryMachines.Bridge.Proof
