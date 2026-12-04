-- Prove2me | Theorems.hex_1e.hex_60.Thm_GlobalTheory_CompanionTheory_ApproxK_peak
-- name    : GlobalTheory.CompanionTheory.ApproxK.peak
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:16:21.288514+00:00
-- url     : https://prove2.me/theorems/1e60d706-2b27-5e94-b302-7f06a22b2a8f
-- title:
--   Approx K: peak
-- statement:
--   The Approx K construction uses the peak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/L1NormSectionBound.lean#L240-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/L1NormSectionBound.lean#L240-L271

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ApproxK
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveK
open GlobalTheory.CompanionTheory.KerUniq
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace msK
variable {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_21
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_22
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_23
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_25
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_27
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_29
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_32
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_33
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_35
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_36
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_37
variable {E : KMod n} {β : Mat n → ℝ}

theorem GlobalTheory.CompanionTheory.ApproxK.peak {_ : MeasurableSpace (G n)} [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
    (w : ℕ → G n → ℝ) (hwc : ∀ j, Continuous (w j)) (hws : ∀ j, HasCompactSupport (w j)) (hw0 : ∀ j y, 0 ≤ w j y)
    (h1 : ∀ j, ∫ y, w j y ∂μ = 1)
    (hU : ∀ U ∈ 𝓝 (1 : Mat n), ∀ᶠ j in atTop, ∀ y : G n, y.val ∉ U → w j y = 0)
    (g : Mat n → ℂ) (hg : ContinuousOn g (GLs n)) :
    Tendsto (fun j => ∫ y : G n, w j y • g y.val ∂μ) atTop (𝓝 (g 1)) := by sorry
