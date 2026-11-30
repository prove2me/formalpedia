-- Prove2me | Theorems.hex_05.hex_c4.Thm_GlobalTheory_T_betaInf_eq_integral_of_integrable_coefficient
-- name    : GlobalTheory.T.betaInf_eq_integral_of_integrable_coefficient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:05.809127+00:00
-- url     : https://prove2.me/theorems/05c4b307-f789-52e7-9c02-f256fc1218fa
-- title:
--   T: beta Inf eq integral of integrable coefficient
-- statement:
--   The T construction uses the beta Inf eq integral of integrable coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BetaInfEqIntegralOfIntegrableCoefficientStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BetaInfEqIntegralOfIntegrableCoefficientStatement.lean#L8-L9

import Mathlib
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaInfEqIntegralOfIntegrableCoefficient
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_ed.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaInfEqIntegralOfIntegrableCoefficientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.betaInf_eq_integral_of_integrable_coefficient : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (A : ℝ) (F : Mx k r → (Wq →L[ℂ] Wp)), B.AB k r ≤ A → B.InCC A 4 F → Integrable (B.Ph D F F) D.μSS → B.betaInf D F F = ∫ p, B.xiTau D (1, 1) p * B.Ph D F F p ∂D.μSS := by sorry
