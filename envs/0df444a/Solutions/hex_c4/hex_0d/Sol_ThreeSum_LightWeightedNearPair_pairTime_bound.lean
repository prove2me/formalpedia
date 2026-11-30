-- Prove2me | solution 1 for ThreeSum.LightWeightedNearPair.pairTime_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:09:28.591199+00:00
-- url     : https://prove2.me/submissions/d5218bda-856b-4261-9684-f99dba239818

import Definitions.hex_29.hex_b5.Def_Submission_Weighted_KernelProgram
import Definitions.hex_9a.hex_b0.Def_Submission_Weighted_NearSourceWords
import Definitions.hex_44.hex_3c.Def_Submission_Weighted_NearPair
import Theorems.hex_07.hex_54.Thm_ThreeSum_LightCacheEnumeration_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_dc.hex_21.Thm_ThreeSum_LightTernaryDivide_time_bound
import Theorems.hex_d3.hex_b9.Thm_ThreeSum_LightTernaryEnumeration_time_bound
import Theorems.hex_2c.hex_14.Thm_ThreeSum_LightTernaryEulerMemo_time_bound
import Theorems.hex_68.hex_27.Thm_ThreeSum_LightTernaryEulerRow_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound
import Theorems.hex_91.hex_a0.Thm_ThreeSum_LightTernaryQueryLookup_time_bound
import Theorems.hex_40.hex_d4.Thm_ThreeSum_LightTernaryRankTable_time_bound
import Theorems.hex_0d.hex_74.Thm_ThreeSum_LightWeightedEulerMetadata_time_bound
import Theorems.hex_99.hex_e5.Thm_ThreeSum_LightWeightedNearEnumeration_time_bound
import Theorems.hex_1b.hex_a1.Thm_ThreeSum_LightWeightedNearSetup_time_bound
import Theorems.hex_3c.hex_16.Thm_ThreeSum_LightWeightedNearSource_time_bound
import Theorems.hex_81.hex_12.Thm_ThreeSum_LightWeightedPredecessorTable_time_bound
import Theorems.hex_d0.hex_d2.Thm_ThreeSum_LightWeightedPredecessor_time_bound


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedNearPair
open Light ThreeSum.LightSubsetAddress
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace ThreeSum.LightWeightedNearPair
theorem _root_.solution (N rows : ℕ) (f g : Config) :
    pairTime N rows f g≤23000*
      (N+f.L+g.L+Nat.log 2 (f.V+1)+Nat.log 2 (g.V+1)+3)^3*(rows+1) := by
  let K := N+f.L+g.L+Nat.log 2 (f.V+1)+Nat.log 2 (g.V+1)+3
  have hK : 1≤K := by omega
  have hf := LightWeightedNearSource.time_bound (N := N) (L := f.L) (rows := rows)
    (stages := 2*N-f.h) (V := f.V) (by omega)
  have hg := LightWeightedNearSource.time_bound (N := N) (L := g.L) (rows := rows)
    (stages := 2*N-g.h) (V := g.V) (by omega)
  have hfK : time N rows f≤11000*K^3*(rows+1) := by
    calc
      _≤11000*(N+f.L+Nat.log 2 (f.V+1)+3)^3*(rows+1) := hf
      _≤11000*K^3*(rows+1) := by gcongr; omega
  have hgK : time N rows g≤11000*K^3*(rows+1) := by
    calc
      _≤11000*(N+g.L+Nat.log 2 (g.V+1)+3)^3*(rows+1) := hg
      _≤11000*K^3*(rows+1) := by gcongr; omega
  have hkpow : 1≤K^3 := one_le_pow₀ hK
  have hsmall : LightTernaryProduct.time rows+1000≤1000*K^3*(rows+1) := by
    unfold LightTernaryProduct.time
    have hKthree : 3≤K := by omega
    have hpow : 3≤K^3 := hKthree.trans (le_self_pow (by omega) (by decide))
    nlinarith
  unfold pairTime
  change _≤23000*K^3*(rows+1)
  nlinarith only [hfK,hgK,hsmall]
end ThreeSum.LightWeightedNearPair
