-- Prove2me | Theorems.hex_20.hex_57.Thm_GlobalTheory_CompanionTheory_SplitRatio_lintegral_sq_ne
-- name    : GlobalTheory.CompanionTheory.SplitRatio.lintegral_sq_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:36.519785+00:00
-- url     : https://prove2.me/theorems/2057c8da-345b-5f56-a554-9ac75dd6a711
-- title:
--   Split Ratio: lintegral sq ne
-- statement:
--   The Split Ratio construction uses the lintegral sq ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/WeilRepresentationSplittingsDiffer.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/WeilRepresentationSplittingsDiffer.lean#L12-L27

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_05.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivarianceStatement
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_77.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationSplittingsDiffer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitRatio

theorem GlobalTheory.CompanionTheory.SplitRatio.lintegral_sq_ne {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : X → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {x : X} (hx : f x ≠ 0) : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≠ 0 ∧ ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≠ ⊤ := by sorry
