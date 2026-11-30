-- Prove2me | solution 1 for OccurM.prepares_rencC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:57:58.663567+00:00
-- url     : https://prove2.me/submissions/22237a76-5601-4cbc-9f3a-4f5313933482

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_fe.Def_OccurM_TiedDefs
import Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
import Definitions.hex_9a.hex_52.Def_VariableBound_Paper_Rename_Code
import Definitions.hex_fc.hex_7f.Def_VariableBound_Paper_Rename_Cert
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_c5.hex_d2.Def_OccurM_Prep
import Theorems.hex_f3.hex_fb.Thm_VariableBound_Rename_allOccur_ren
import Theorems.hex_f8.hex_2a.Thm_VariableBound_Rename_isKCNF_ren
import Theorems.hex_1a.hex_cb.Thm_VariableBound_Rename_length_ren
import Theorems.hex_ed.hex_be.Thm_VariableBound_Rename_numSat_ren
import Theorems.hex_cb.hex_38.Thm_VariableBound_Rename_rencC_encC


set_option autoImplicit false
section
section
open OccurM
open Groundwork MainTheoremForms ClausesOccur VariableBound.Rename
open Sat3 (CNF)
namespace OccurM
theorem _root_.solution : Prepares rencC := fun _ _ φ hk hφ =>
  ⟨ren φ, isKCNF_ren φ hφ, allOccur_ren φ, length_ren φ, numSat_ren φ, rencC_encC φ hk hφ.1⟩
end OccurM
