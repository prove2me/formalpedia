-- Prove2me | Theorems.hex_15.hex_d0.Thm_P2M_ChowFormHeightComparison__CF_C_mem_minimalPrimes_of_mem_support_866c950ac534
-- name    : P2M_ChowFormHeightComparison__CF_C_mem_minimalPrimes_of_mem_support_866c950ac534
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:21:09.324334+00:00
-- url     : https://prove2.me/theorems/15d072f2-7005-5cfe-8708-1fb48d2cd5f1
-- title:
--   P2 M Chow Form Height Comparison  CF C mem minimal Primes of mem support 866c950ac534: P2 M Chow Form Height Comparison  CF C mem minimal Primes of mem support 866c950ac534
-- statement:
--   The P2 M Chow Form Height Comparison  CF C mem minimal Primes of mem support 866c950ac534 construction uses the P2 M Chow Form Height Comparison  CF C mem minimal Primes of mem support 866c950ac534 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L74-L77

import Definitions.hex_c8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Assembly
import Definitions.hex_34.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMeetNull
import Definitions.hex_f6.hex_4c.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesOfMemSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {n : ℕ}

theorem P2M_ChowFormHeightComparison__CF_C_mem_minimalPrimes_of_mem_support_866c950ac534 {J W : Ideal (MvPolynomial (Fin n) ℂ)}
    (hW : W ∈ (fundCycle J).support) : W ∈ J.minimalPrimes := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«mem_minimalPrimes_of_mem_support» := P2M_ChowFormHeightComparison__CF_C_mem_minimalPrimes_of_mem_support_866c950ac534
