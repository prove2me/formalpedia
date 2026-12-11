-- Prove2me | Theorems.hex_3f.hex_7c.Thm_GlobalTheory_CompanionTheory_RSPlane_lintegral_shells
-- name    : GlobalTheory.CompanionTheory.RSPlane.lintegral_shells
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:56:10.693943+00:00
-- url     : https://prove2.me/theorems/3f7c5ca6-bbd9-5373-a852-229db434a9c9
-- title:
--   RSPlane: lintegral shells
-- statement:
--   The RSPlane construction uses the lintegral shells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L120-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L120-L129

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.lintegral_shells (μ : Measure (Fin 2 → F)) (h0 : μ {0} = 0) (H : (Fin 2 → F) → ℝ≥0∞)
    (h : ℤ → ℝ≥0∞) (hH : ∀ n, ∀ r ∈ shell F n, H r = h n) :
    ∫⁻ r, H r ∂μ = ∑' n, h n * μ (shell F n) := by sorry
