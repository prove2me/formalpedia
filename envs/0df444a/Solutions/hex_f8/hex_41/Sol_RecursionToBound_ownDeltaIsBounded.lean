-- Prove2me | solution 1 for RecursionToBound.ownDeltaIsBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:40:05.578062+00:00
-- url     : https://prove2.me/submissions/1ff82cb3-d0a1-4af7-bda5-c549f779367b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_52.hex_1f.Def_StepSparsify_CalLeaves
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_67.hex_6c.Def_VariableBound_Printed_VariablesA_Main
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_7c.Def_RecursionToBound_Tree
import Theorems.hex_36.hex_57.Thm_RecursionToBound_Eps_one_le_alpha
import Theorems.hex_b9.hex_8b.Thm_SparsificationLemma_Cal_gen
import Theorems.hex_d3.hex_b7.Thm_SparsificationLemma_StepSparsify_one_le_alpha
import Theorems.hex_03.hex_a2.Thm_SparsificationLemma_stNoTaut


set_option autoImplicit false
section
section
open RecursionToBound
open Finset Turing Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK VariableBound VariableBound.Net SparsificationLemma MainTheoremForms PairsToBound
open PaddedDescent.F.Mark (occ)
open Sat3 (CNF)
namespace RecursionToBound
theorem _root_.solution : OwnDeltaIsBounded := by
  intro k n r ψ hk h1 h2 hψ Φ hΦ
  have hα := Eps.one_le_alpha hk h1 h2
  have hψ' : IsKCNF k n (noTaut ψ) := (stNoTaut ψ).2.1 k n hψ
  have h : ∀ v, occN Φ v ≤ occBound k r := ((Cal.gen hα (by omega) hψ').2.2.1 Φ hΦ).2
  have h2 : 2 ≤ occBound k r := by
    unfold occBound
    omega
  exact max_le h2 (Finset.sup_le fun v _ => h v)
end RecursionToBound
