-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.thin_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:15.449427+00:00
-- url     : https://prove2.me/submissions/eca094a7-d566-47f2-8da0-8bcbb1145f4b

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_df.hex_45.Thm_GlobalTheory_Core_RkFamModel_recd_share
import Theorems.hex_07.hex_47.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_clear
import Theorems.hex_0a.hex_56.Thm_GlobalTheory_Core_Rk_FamInh_recd_share


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (p p' : LvP) {ε : ℝ} (h52 : ε < 1 / 52) :
    ¬ (fam p (fun _ => 0) 1).RKWeakOver (clsN p' fun x => ⌈x⌉₊) ε := by
  rintro ⟨CT, h⟩
  obtain ⟨x₀, h⟩ := h.exists
  obtain ⟨i, u, D', u', ⟨t, rfl⟩, -, -, hu⟩ := h (max x₀ 1) (le_max_left _ _) ⟨(0 : Formalism.BasicNotions.Examples₂.R0.A)⟩
  have hu' := (recd_share p' t 0 ⌈max x₀ 1⌉₊ u' _).1 hu
  have hx : 1 ≤ max x₀ 1 := le_max_right _ _
  clear hu u' u i h
  generalize max x₀ 1 = x at hx hu'
  have h1 : x ^ (-1 : ℝ) ≤ x ^ (-(12 * ε)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 := Nat.le_ceil x
  have h3 : x⁻¹ * x = 1 := inv_mul_cancel₀ (by linarith)
  have h4 : 0 < x⁻¹ := by positivity
  have h5 : x⁻¹ * ((⌈x⌉₊ : ℝ) + 1) ≤ x ^ (-(12 * ε)) * ((⌈x⌉₊ : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith
end GlobalTheory.Core.RkOverModel
