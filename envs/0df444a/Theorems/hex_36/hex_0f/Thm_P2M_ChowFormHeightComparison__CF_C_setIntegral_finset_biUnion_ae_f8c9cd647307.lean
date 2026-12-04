-- Prove2me | Theorems.hex_36.hex_0f.Thm_P2M_ChowFormHeightComparison__CF_C_setIntegral_finset_biUnion_ae_f8c9cd647307
-- name    : P2M_ChowFormHeightComparison__CF_C_setIntegral_finset_biUnion_ae_f8c9cd647307
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:21:29.911399+00:00
-- url     : https://prove2.me/theorems/360fd32c-3273-56af-9897-3af619446414
-- title:
--   P2 M Chow Form Height Comparison  CF C set Integral finset bi Union ae f8c9cd647307: P2 M Chow Form Height Comparison  CF C set Integral finset bi Union ae f8c9cd647307
-- statement:
--   The P2 M Chow Form Height Comparison  CF C set Integral finset bi Union ae f8c9cd647307 construction uses the P2 M Chow Form Height Comparison  CF C set Integral finset bi Union ae f8c9cd647307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L53-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L53-L72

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

theorem P2M_ChowFormHeightComparison__CF_C_setIntegral_finset_biUnion_ae_f8c9cd647307 {ι X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (t : Finset ι) {s : ι → Set X} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → μ (s i ∩ s j) = 0) (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«setIntegral_finset_biUnion_ae» := P2M_ChowFormHeightComparison__CF_C_setIntegral_finset_biUnion_ae_f8c9cd647307
