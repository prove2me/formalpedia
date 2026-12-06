-- Prove2me | Theorems.hex_13.hex_fb.Thm_GlobalTheory_ThK_Dbl_Hgt_count_ad
-- name    : GlobalTheory.ThK.Dbl.Hgt.count_ad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:17:43.537926+00:00
-- url     : https://prove2.me/theorems/13fb69c0-1801-50ed-8076-2cb09862a278
-- title:
--   Hgt: count ad
-- statement:
--   The Hgt construction uses the count ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompactBound.lean#L135-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompactBound.lean#L135-L194

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.Dbl.Hgt.count_ad (hF : IsTotallyReal F) {B κ : Type} [Ring B] [Algebra (AF F) B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [ContinuousSMul (AF F) B] [Fintype κ] (c : B ≃ₗ[AF F] (κ → AF F)) (hc : Continuous c) (hc' : Continuous c.symm)
    (H : Subgroup Bˣ) (hH : IsClosed (H : Set Bˣ)) {Ω : Set B} (hΩ : IsCompact Ω) {Ω₀ : Set (AF F)} (h₀ : IsCompact Ω₀)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ (R : ℝ≥0) (C : ℝ≥0∞) (b : ℝ≥0), 1 ≤ R ∧ C ≠ ⊤ ∧ (∀ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω₀ → absE F E u ≤ R) ∧ ∀ j : ℕ,
      μ {g | ∃ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω₀ ∧ (1 / 2 : ℝ) ^ j ≤ absE F E u ∧
        Algebra.norm (AF F) u.1 • g.1.1 ∈ Ω ∧ Algebra.norm (AF F) u.1 • (g⁻¹).1.1 ∈ Ω} ≤ C * b ^ j := by sorry
