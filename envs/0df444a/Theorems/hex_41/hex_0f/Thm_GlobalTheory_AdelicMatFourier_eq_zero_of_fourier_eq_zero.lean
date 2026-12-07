-- Prove2me | Theorems.hex_41.hex_0f.Thm_GlobalTheory_AdelicMatFourier_eq_zero_of_fourier_eq_zero
-- name    : GlobalTheory.AdelicMatFourier.eq_zero_of_fourier_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:18:57.663133+00:00
-- url     : https://prove2.me/theorems/410f79a3-be9a-5b29-9d2c-611ef10e7da8
-- title:
--   Adelic Mat Fourier: eq zero of fourier eq zero
-- statement:
--   The Adelic Mat Fourier construction uses the eq zero of fourier eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFourierEqZero.lean#L260-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFourierEqZero.lean#L260-L280

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicMatFourier

theorem GlobalTheory.AdelicMatFourier.eq_zero_of_fourier_eq_zero : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (m n : ℕ) (μ : Measure (Mx D m n)), μ.IsAddHaarMeasure → ∀ N : Mx D m n → ℂ, Continuous N → Integrable N μ → (∀ y : Mx D n m, ∫ u : Mx D m n, ψ (Algebra.trace (AF D.host.F) (AE D) (Matrix.trace (HMul.hMul (y : Matrix (Fin n) (Fin m) (AE D)) (u : Matrix (Fin m) (Fin n) (AE D))))) * N u ∂μ = 0) → N = 0 := by sorry
