-- Prove2me | solution 1 for PrintedOrder.countsFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:37:36.734214+00:00
-- url     : https://prove2.me/submissions/2bc88055-f914-4e71-9441-5ba4e27978c5

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_f4.Def_PrintedOrder_Defs
import Definitions.hex_e0.hex_67.Def_PrintedOrder_AddUp
import Definitions.hex_06.hex_0b.Def_SplitCount_Main
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Definitions.hex_c5.hex_80.Def_SplitCount_Cert
import Definitions.hex_fd.hex_df.Def_SplitCount_Host
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic
import Definitions.hex_a1.hex_ca.Def_PrintedOrder_Counting
import Theorems.hex_e9.hex_ab.Thm_PrintedOrder_engineCountsFrom
import Theorems.hex_df.hex_cf.Thm_CountKSat_EndLemmas_CountsTM_mono
import Theorems.hex_3b.hex_e5.Thm_CountKSat_stCertDecU
import Theorems.hex_e5.hex_5f.Thm_CountKSat_stCntToN
import Theorems.hex_43.hex_97.Thm_CountKSat_stDecU
import Theorems.hex_0a.hex_98.Thm_Groundwork_DecodeK_length_enc
import Theorems.hex_03.hex_0e.Thm_Groundwork_Decode_length_enc
import Theorems.hex_b4.hex_1b.Thm_Groundwork_Decode_mem_toN
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_f4.hex_ec.Thm_Groundwork_Prog_SatTopK_length_enc
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_f6.hex_58.Thm_Groundwork_Stepped_mapIn_runs
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
section
open PrintedOrder
open Groundwork Groundwork.Prog Paper CountKSat Eight Eight.ViaGrouping Occ SplitCount
open scoped NNReal
namespace PrintedOrder
theorem _root_.solution (h2 : SplitCount.StStepTwo) : StCOUNTsplitCounts := by
  intro k hk δ hδ
  obtain ⟨ℓ, τ, ⟨hI⟩, c, hS⟩ := engineCountsFrom h2 k hk δ hδ
  refine ⟨ℓ, τ, ?_, c, fun n φ h3 => ?_⟩
  · have := hI
    exact ⟨IsPolyT.mapIn (M := ENGINEsplit k ℓ τ) (stCertDecU k)⟩
  · have hc : ∀ C ∈ Decode.toN φ, C.length ≤ k ∧ ∀ l ∈ C, l.1 < n := by
      intro C hC
      obtain ⟨⟨D, hD, hl⟩, h⟩ := Decode.mem_toN hC
      exact ⟨hl ▸ h3.1 D hD, h⟩
    have hnd : (Decode.toN φ).Nodup := by
      refine List.Nodup.map (List.map_injective_iff.2 fun a b hab => ?_) h3.2
      exact Prod.ext (Fin.ext (Prod.ext_iff.1 hab).1) (Prod.ext_iff.1 hab).2
    obtain ⟨T, r, hT⟩ := hS n (Decode.toN φ) hc hnd
    rw [stCntToN] at r
    refine ⟨T, (Stepped.mapIn_runs (by rw [stDecU k n φ hk h3.1]; exact r)).mono le_rfl ?_, hT⟩
    have hlen := DecodeK.length_enc k φ
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) c)
end PrintedOrder
