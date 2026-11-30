-- Prove2me | solution 2 for OAI.Problem313.BlockAverage.capture_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T02:41:24.517091+00:00
-- url     : https://prove2.me/submissions/09f95d17-8923-48ba-98ac-7d7e7d388f19

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/SharpThreshold/BlockAverage.lean:L40-L59
-- (upload_full_project.md Phase 4): solution for node OAI.Problem313.BlockAverage.capture_lower_bound. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ac.hex_bd.Def_SharpThreshold
import Definitions.hex_ca.hex_48.Def_OAI_Combinatorics_SharpThreshold_Model
import Definitions.hex_08.hex_71.Def_OAI_Combinatorics_SharpThreshold_BlockOrbit
import Definitions.hex_8c.hex_7f.Def_OAI_Combinatorics_SharpThreshold_FourierBasis
import Definitions.hex_bc.hex_22.Def_OAI_Combinatorics_SharpThreshold_FourierOrthogonality
import Definitions.hex_b4.hex_c2.Def_OAI_Combinatorics_SharpThreshold_FourierOption
import Definitions.hex_71.hex_14.Def_OAI_Combinatorics_SharpThreshold_SupportDegree
import Definitions.hex_24.hex_61.Def_OAI_Combinatorics_SharpThreshold_BlockCounting
import Definitions.hex_35.hex_8d.Def_OAI_Combinatorics_SharpThreshold_GraphBlockCapture
import Definitions.hex_2e.hex_84.Def_OAI_Combinatorics_SharpThreshold_Permutation
import Definitions.hex_72.hex_de.Def_OAI_Combinatorics_SharpThreshold_InfluenceReindex
import Definitions.hex_72.hex_5e.Def_OAI_Combinatorics_SharpThreshold_BlockRestrictionSymmetry
import Definitions.hex_5e.hex_e9.Def_OAI_Combinatorics_SharpThreshold_BlockSymmetry
import Definitions.hex_7f.hex_d6.Def_OAI_Combinatorics_SharpThreshold_BlockOrbits
import Definitions.hex_bb.hex_29.Def_OAI_Combinatorics_SharpThreshold_Probability
import Definitions.hex_bc.hex_b0.Def_OAI_Combinatorics_SharpThreshold_FourierVariance
import Definitions.hex_df.hex_d9.Def_OAI_Combinatorics_SharpThreshold_RussoReindex
import Definitions.hex_fa.hex_93.Def_OAI_Combinatorics_SharpThreshold_FourierDerivative
import Definitions.hex_c6.hex_06.Def_OAI_Combinatorics_SharpThreshold_BooleanDerivative

-- ---- from OAI.Combinatorics.SharpThreshold.BlockAverage ----
namespace OAI

universe u v w

noncomputable section

namespace Problem313.BlockAverage

open scoped BigOperators

/-- Exchange the average over blocks with a sum over objects detected by a block. -/
theorem weighted_incidence_sum
    {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (μ : β → ℝ) (w : α → ℝ) (P : β → α → Prop)
    [DecidableRel P] :
    (∑ b, μ b * ∑ s, if P b s then w s else 0) =
      ∑ s, (∑ b, if P b s then μ b else 0) * w s := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : P b s <;> simp [h]

/-- Nonnegative block weights give nonnegative incidence probabilities. -/
theorem incidence_sum_nonneg
    {β : Type v} [Fintype β] (μ : β → ℝ) (P : β → Prop)
    [DecidablePred P] (hμ : ∀ b, 0 ≤ μ b) :
    0 ≤ ∑ b, if P b then μ b else 0 := by
  apply Finset.sum_nonneg
  intro b hb
  split_ifs
  · exact hμ b
  · exact le_rfl

/-- A collection of nonnegative masses detected with probability at least `c`
contributes at least `c` times its total mass to the average detected mass. -/
theorem capture_lower_bound
    {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (μ : β → ℝ) (w : α → ℝ) (P : β → α → Prop)
    [DecidableRel P] (low : Finset α) (c : ℝ)
    (hμ : ∀ b, 0 ≤ μ b) (hw : ∀ s, 0 ≤ w s)
    (hcapture : ∀ s ∈ low, c ≤ ∑ b, if P b s then μ b else 0) :
    c * ∑ s ∈ low, w s ≤ ∑ b, μ b * ∑ s, if P b s then w s else 0 := by
  rw [weighted_incidence_sum, Finset.mul_sum]
  calc
    ∑ s ∈ low, c * w s ≤
        ∑ s ∈ low, (∑ b, if P b s then μ b else 0) * w s := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_right (hcapture s hs) (hw s)
    _ ≤ ∑ s, (∑ b, if P b s then μ b else 0) * w s := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ low)
      intro s hs hnot
      exact mul_nonneg (incidence_sum_nonneg μ (fun b => P b s) hμ) (hw s)

end Problem313.BlockAverage

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem313 OAI.Problem313.BlockAverage
open scoped BigOperators


theorem solution.{u,v} : type_of% @_root_.OAI.Problem313.BlockAverage.capture_lower_bound.{u,v} := @_root_.OAI.Problem313.BlockAverage.capture_lower_bound.{u,v}
