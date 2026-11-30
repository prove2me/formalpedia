-- Prove2me | solution 1 for Paper.network_total_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:44:12.130236+00:00
-- url     : https://prove2.me/submissions/be4d0253-acbb-43f6-af6d-ecbccf962a9a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_73.hex_1d.Def_Paper_SecLevel_Recursion
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_0c.hex_ff.Def_StepMachines_Math_SatArith
import Definitions.hex_c0.hex_5c.Def_StepMachineStatements
import Definitions.hex_d5.hex_4e.Def_StepMachines_Prog_BruteE
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_cd.hex_25.Def_StepMachines_Math_RebalanceArith
import Definitions.hex_a0.hex_b0.Def_StepMachines_Prog_GridLoop
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_63.hex_8c.Def_StepMachines_Math_SparsifyList
import Definitions.hex_3e.hex_d1.Def_ToTuring_Poly_Count
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_a6.hex_9d.Def_Paper_SecProof_Proof
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_fd.hex_09.Thm_Groundwork_Prog_Count_U_wordNet
import Theorems.hex_3b.hex_e2.Thm_Groundwork_SatNet_U_net_le
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Paper
open Groundwork Groundwork.Prog Finset
namespace Paper
theorem _root_.solution {g : ℕ} (hg : 0 < g) (Φ : Formula) : (networkOf g Φ).U ≤ 6 * Φ.length := by
  rw [Count.U_wordNet hg]
  exact SatNet.U_net_le
end Paper
