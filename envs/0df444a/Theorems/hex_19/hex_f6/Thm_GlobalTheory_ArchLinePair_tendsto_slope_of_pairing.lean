-- Prove2me | Theorems.hex_19.hex_f6.Thm_GlobalTheory_ArchLinePair_tendsto_slope_of_pairing
-- name    : GlobalTheory.ArchLinePair.tendsto_slope_of_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:19.070768+00:00
-- url     : https://prove2.me/theorems/19f6b044-81b9-5b11-8335-e915f4581aac
-- title:
--   Arch Line Pair: tendsto slope of pairing
-- statement:
--   The Arch Line Pair construction uses the tendsto slope of pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLineGoodModelPolynomial.lean#L24-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLineGoodModelPolynomial.lean#L24-L110

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanLineIntertwinesRealSchrodinger
import Definitions.hex_60.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParameterOperatorUnique
import Definitions.hex_37.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPairingCoordinatesSchrodingerFolland
import Definitions.hex_1b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticGroupMatrixOfPreservesPhaseSpace
import Definitions.hex_45.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzOneParameterGroupFormulaStatement
import Definitions.hex_1c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSymplecticLieEqExpOneParamStatement
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory.ArchUniq MeasureTheory Filter Topology
open scoped SchwartzMap Classical Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchLinePair

theorem GlobalTheory.ArchLinePair.tendsto_slope_of_pairing (hP : GlobalTheory.FunPr.Hypotheses₂) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (P : V → V → ℝ) (hp : IsPairing P)
    (A : ℝ → (V × V) →ₗ[ℝ] (V × V)) (T : ℝ → 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ))
    (hAc : ∀ v, Continuous fun t => A t v) (hA0 : ∀ v, A 0 v = v) (hAm : ∀ s t v, A (s + t) v = A s (A t v))
    (hAo : ∀ t v v', omega P (A t v) (A t v') = omega P v v')
    (hT0 : ∀ f, T 0 f = f) (hTm : ∀ s t f, T (s + t) f = T s (T t f))
    (hTi : ∀ t v (f f₁ : 𝓢(V, ℂ)), ⇑f₁ = schrF P v ⇑f → ⇑(T t f₁) = schrF P (A t v) ⇑(T t f))
    (hTu : ∀ μ : Measure V, μ.IsAddHaarMeasure → ∀ t f, ∫⁻ x, ‖T t f x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ)
    (hTc : ∀ f y, Continuous fun t => T t f y) (f : 𝓢(V, ℂ)) :
    ∃ g : 𝓢(V, ℂ), Tendsto (fun t : ℝ => t⁻¹ • (T t f - f)) (𝓝[≠] 0) (𝓝 g) := by sorry
