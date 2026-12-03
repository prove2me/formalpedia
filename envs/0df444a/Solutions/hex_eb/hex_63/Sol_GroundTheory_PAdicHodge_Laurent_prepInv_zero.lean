-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.prepInv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:46:00.718142+00:00
-- url     : https://prove2.me/submissions/e6c29f78-c4f8-4a80-9bc5-2c1181696d23

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_d1.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_zero
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {τ₁ τ₂ : ℝ} {L H : ℤ} {f : ℤ → K} {F₁ F₂ lam : ℝ}
variable (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hLH : L ≤ H) (h₁ : ConvergesAt f τ₁)
  (h₂ : ConvergesAt f τ₂) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂)
  (hL : ‖f L‖ * τ₁ ^ L = F₁) (hL' : ∀ i, ‖f i‖ * τ₁ ^ i ≤ F₁)
  (hH : ‖f H‖ * τ₂ ^ H = F₂) (hH' : ∀ i, ‖f i‖ * τ₂ ^ i ≤ F₂)
  (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
  (he₁ : gaussNorm (f - trunc f (Set.Icc L H)) τ₁ ≤ lam * F₁)
  (he₂ : gaussNorm (f - trunc f (Set.Icc L H)) τ₂ ≤ lam * F₂)
include hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ hL hL' hH hH' hlam0 hlam1 he₁ he₂
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution : PrepInv τ₁ τ₂ L H f F₁ F₂ lam 0 := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  refine ⟨fun n hn => ?_, ?_, ?_, convergesAt_single 0 1 τ₁, convergesAt_single 0 1 τ₂, ?_, ?_,
    ?_, ?_⟩
  · have : n ∉ Set.Icc L H := fun hm => by simp only [Set.mem_Icc] at hm; omega
    simp [prepSeq, trunc, Set.indicator_of_notMem this]
  · simp only [prepSeq, sub_self, gaussNorm_zero]; positivity
  · simp only [prepSeq, sub_self, gaussNorm_zero]; positivity
  · simp only [prepSeq, sub_self, gaussNorm_zero]; exact hlam0
  · simp only [prepSeq, sub_self, gaussNorm_zero]; exact hlam0
  · simp only [prepSeq, cmul_single_zero_one, zero_add, pow_one]; exact he₁
  · simp only [prepSeq, cmul_single_zero_one, zero_add, pow_one]; exact he₂
end GroundTheory.PAdicHodge.Laurent
