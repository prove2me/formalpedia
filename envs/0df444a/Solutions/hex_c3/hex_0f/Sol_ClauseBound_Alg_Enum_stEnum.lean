-- Prove2me | solution 1 for ClauseBound.Alg.Enum.stEnum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:52:44.377016+00:00
-- url     : https://prove2.me/submissions/ac03baad-65e3-49ab-8665-ff6b16e2225b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
import Definitions.hex_a4.hex_35.Def_StepMachines_Math_CodeSeq
import Definitions.hex_77.hex_85.Def_Groundwork_Net_Net
import Definitions.hex_b4.hex_44.Def_ClauseBound_Alg_Enum
import Theorems.hex_4f.hex_ae.Thm_ClauseBound_Alg_Enum_value_eq_sum_labels
import Theorems.hex_01.hex_af.Thm_ClauseBound_Alg_Enum_two_mul_enumBits
import Theorems.hex_23.hex_e1.Thm_ClauseBound_Alg_Enum_tuples_eq
import Theorems.hex_28.hex_c5.Thm_ClauseBound_Alg_Enum_sum_words_eq
import Theorems.hex_db.hex_16.Thm_ClauseBound_Alg_Enum_term_eq
import Theorems.hex_09.hex_3c.Thm_ClauseBound_Alg_Enum_enumF_eq
import Theorems.hex_ce.hex_a8.Thm_Groundwork_SatNet_term_eq


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.Enum
open Finset Groundwork Groundwork.Prog PaddedDescent.F
namespace ClauseBound.Alg.Enum
theorem _root_.solution : StEnum := by
  intro C pad g F c N hN hE hn
  refine ⟨?_, two_mul_enumBits hN⟩
  rw [value_eq_sum_labels N [], sum_congr rfl (term_eq hN), tuples_eq hN, ← sum_words_eq]
  exact enumF_eq pad g F c hE hn
end ClauseBound.Alg.Enum
