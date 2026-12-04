-- Prove2me | Theorems.hex_2d.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_integrable_avg_fa7eec473df8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_integrable_avg_fa7eec473df8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:24.924543+00:00
-- url     : https://prove2.me/theorems/2d1d48a4-adcf-505c-81c9-13d1ac0b2c69
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth integrable avg fa7eec473df8: P2 M Global Theory Companion Theory Hypotheses  HCA Growth integrable avg fa7eec473df8
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth integrable avg fa7eec473df8 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth integrable avg fa7eec473df8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L52-L56

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {μ : Measure G} {φ B : G → ℝ} {ρ : G → (H →L[ℂ] H)}
variable (hφ : Continuous φ) (hφ0 : ∀ g, 0 < φ g) (hρ : ∀ v, Continuous fun g => ρ g v)
  (hB : Integrable B μ) (hb : ∀ g x y, φ g * (‖ρ g x‖ * ‖ρ g y‖) ≤ B g * (‖x‖ * ‖y‖))
include hφ hφ0 hρ hB hb

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_integrable_avg_fa7eec473df8 (x y : H) : Integrable (fun g => (φ g : ℂ) * ⟪ρ g x, ρ g y⟫_ℂ) μ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«integrable_avg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_integrable_avg_fa7eec473df8
