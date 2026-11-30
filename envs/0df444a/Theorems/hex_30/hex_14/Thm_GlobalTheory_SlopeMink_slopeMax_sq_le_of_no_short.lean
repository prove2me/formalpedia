-- Prove2me | Theorems.hex_30.hex_14.Thm_GlobalTheory_SlopeMink_slopeMax_sq_le_of_no_short
-- name    : GlobalTheory.SlopeMink.slopeMax_sq_le_of_no_short
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:00:09.541364+00:00
-- url     : https://prove2.me/theorems/30146399-acbf-5f0f-a3d3-c7124dcb29ba
-- title:
--   Slope Mink: slope Max sq le of no short
-- statement:
--   The Slope Mink construction uses the slope Max sq le of no short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeSqLeOfNoShortVector.lean#L31-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeSqLeOfNoShortVector.lean#L31-L73

import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_24.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeSqLeOfNoShortVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt
noncomputable section
open GlobalTheory GlobalTheory.SlopeMink

theorem GlobalTheory.SlopeMink.slopeMax_sq_le_of_no_short : ∀ (K V : Type) [Field K] [NumberField K] [IsTotallyComplex K] [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (N : (K →+* ℂ) → V → ℝ) (L : Submodule (𝓞 K) V)
    (La : ℝ), HasGram N → (∀ σ x, N ((starRingEnd ℂ).comp σ) x = N σ x) → L.FG → L ≠ ⊥ →
    (∀ x ∈ L, x ≠ 0 → -La ≤ (∑ σ : K →+* ℂ, Real.log (N σ x)) / (Module.finrank ℚ K : ℝ)) →
    slopeMax_sq N L ≤ 2 * La + Real.log (Module.finrank K V : ℝ) +
      Real.log |(discr K : ℝ)| / (Module.finrank ℚ K : ℝ) := by sorry
