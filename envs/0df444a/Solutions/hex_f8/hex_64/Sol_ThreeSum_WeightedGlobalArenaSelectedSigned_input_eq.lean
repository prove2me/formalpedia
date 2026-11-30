-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaSelectedSigned.input_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T23:29:27.322263+00:00
-- url     : https://prove2.me/submissions/5a47fead-c739-4713-83ea-e2e62d3b0f42

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d6.hex_ab.Def_Submission_Weighted_Global_TernaryArenaSelectedTerminal
import Definitions.hex_a8.hex_20.Def_Submission_Weighted_Global_TernarySignedFeatureHash
import Definitions.hex_30.hex_c1.Def_Submission_Weighted_Global_TernaryArenaNativeComplete
import Definitions.hex_04.hex_0a.Def_Submission_Weighted_Global_TernaryArenaSelectedSigned
import Theorems.hex_08.hex_8a.Thm_ThreeSum_WeightedGlobalArenaSelectedSigned_selectedHash_raw
import Theorems.hex_f1.hex_a5.Thm_Light_MatAt_congr
import Theorems.hex_6b.hex_b0.Thm_Light_Seg_congr
import Theorems.hex_b2.hex_8c.Thm_ThreeSum_LightKaratsuba_ProductAt_congr


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSelectedSigned
open TernarySignedReduction TernarySignedLayout WeightedGlobalNativeRequesterCoverage
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSelectedBudgets
open WeightedGlobalArenaSelectedTerminal WeightedGlobalArenaBudgetExistence WeightedGlobalCoverGoodMaps
set_option maxHeartbeats 5000000
variable {p m F : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalArenaSelectedSigned
theorem _root_.solution (I : Input) (A : Inputs) (s : State (p := p) A) (r U radix nA : ℕ)
    (X B C : ℕ→ℤ) :
    WeightedGlobalArenaSelectedTerminal.input (base I A.J nA) A s
      (left U radix A.J B) (right U radix A.J C) (requester U radix A.J X) r=
      WeightedGlobalArenaNativeComplete.input I U radix nA (selectedHash A s r) X B C := by
  have hL (j : ℕ) : sourceLeft (selectedHash A s r) U radix (B j)=
      hashMap A s r (fun t => (left U radix A.J B j t.val : ZMod p)) := selectedHash_raw A s r _
  have hR (j : ℕ) : sourceRight (selectedHash A s r) U radix (C j)=
      hashMap A s r (fun t => (right U radix A.J C j t.val : ZMod p)) := selectedHash_raw A s r _
  have hO (j : ℕ) : target (selectedHash A s r) U radix X j=
      (TernaryExtensionEncoding.coefficientCode
        (hashMap A s r (fun t => (requester U radix A.J X j t.val : ZMod p))) : ℤ) := by
    unfold target
    rw [selectedHash_raw]
    rfl
  unfold WeightedGlobalArenaSelectedTerminal.input WeightedGlobalArenaPrefixGroups.input base WeightedGlobalArenaNativeComplete.input
  congr 1
  · funext j
    rw [hL]
    rfl
  · funext j
    rw [hR]
    rfl
  · funext j
    rw [hO]
    rfl
end ThreeSum.WeightedGlobalArenaSelectedSigned
