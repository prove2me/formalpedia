-- Prove2me | solution 1 for SparsificationLemma.TreeWalk.sparsifies_tau
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:37:32.557203+00:00
-- url     : https://prove2.me/submissions/7e04af27-8358-4b4d-b792-db7ce24508fd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6e.hex_45.Def_SparsificationLemma_Geo_Defs
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Definitions.hex_42.hex_20.Def_SparsificationLemma_Geo_Thr
import Definitions.hex_b4.hex_82.Def_SparsificationLemma_Geo_Tau
import Definitions.hex_aa.hex_21.Def_SparsificationLemma_Geo_Eps
import Definitions.hex_8f.hex_91.Def_SparsificationLemma_Iface
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_1b.hex_0d.Def_UniformInK_Spars_Thresholds
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_50.hex_92.Def_SparsificationLemma_TreeWalk_Walk
import Theorems.hex_4c.hex_8d.Thm_SparsificationLemma_TreeWalk_iface
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_e6.hex_c2.Thm_SparsificationLemma_Gen_ok_of
import Theorems.hex_e1.hex_c2.Thm_SparsificationLemma_Geo_le_bsumU
import Theorems.hex_79.hex_ff.Thm_SparsificationLemma_Geo_stThrGeo
import Theorems.hex_7d.hex_e2.Thm_UniformInK_Leaves_le_bsumU
import Theorems.hex_36.hex_f8.Thm_WidthK_ProgMain_iface
import Theorems.hex_14.hex_ef.Thm_WidthK_ProgMain_sparsify_prog_of
import Theorems.hex_7e.hex_91.Thm_WidthK_Refine_stRefines
import Theorems.hex_62.hex_72.Thm_WidthK_Thresholds_sum_choose_le_two_rpow
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.TreeWalk
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat UniformInK SparsificationLemma.Geo
open Groundwork.Prog.SatTopK (Sparsifies)
variable {k τ : ℕ}
namespace SparsificationLemma.TreeWalk
theorem _root_.solution {ε : ℝ} (hk : 1 ≤ k) (hτ : 8 * k ≤ τ)
    (hε : ((k : ℝ) / (τ : ℝ)) * Real.logb 2 (Real.exp 1 * (τ : ℝ) * (bsumU τ k : ℝ)) ≤ ε) :
    Sparsifies k ε (stepK (thetaU τ) k) rootP (bsumU τ k) (leafCU τ k) (2 ^ k) := by
  intro n ψ hψ
  have hT : (k - 1) * n < ((k - 1) * n / τ + 1) * τ := by
    calc (k - 1) * n < τ * ((k - 1) * n / τ + 1) := Nat.lt_mul_div_succ _ (by omega : 0 < τ)
      _ = ((k - 1) * n / τ + 1) * τ := Nat.mul_comm _ _
  obtain ⟨c1, c2, c3, c4⟩ := ProgMain.sparsify_prog_of (iface hk hτ n) (Refine.stRefines _ k (stThrGeo k τ hk hτ).pos) hT ψ (Gen.ok_of hψ)
    fun C hC => (hψ C hC).2
  refine ⟨?_, c2, c3, c4⟩
  have h1 : ∑ j ∈ range ((k - 1) * n / τ + 1), (bsumU τ k * n).choose j ≤ ∑ j ∈ range (k * n / τ + 1), (bsumU τ k * n).choose j :=
    sum_le_sum_of_subset (range_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le k 1)))))
  calc ((leaves (stepK (thetaU τ) k) (bsumU τ k * n) (rootP ψ)).length : ℝ)
      ≤ ((∑ j ∈ range (k * n / τ + 1), (bsumU τ k * n).choose j : ℕ) : ℝ) := by exact_mod_cast c1.trans h1
    _ ≤ (2 : ℝ) ^ (ε * (n : ℝ)) := Thresholds.sum_choose_le_two_rpow (by omega) (le_bsumU (by omega)) hε n
end SparsificationLemma.TreeWalk
