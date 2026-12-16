-- Prove2me | Theorems.hex_33.hex_6b.Thm_GlobalTheory_T_adelicFourier_mem_schwartz_totallyReal
-- name    : GlobalTheory.T.adelicFourier_mem_schwartz_totallyReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:22:52.597416+00:00
-- url     : https://prove2.me/theorems/336b81de-9940-5c86-a6b1-73e5d573ca90
-- title:
--   T: adelic Fourier mem schwartz totally Real
-- statement:
--   The T construction uses the adelic Fourier mem schwartz totally Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierMemSchwartzTotallyRealStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierMemSchwartzTotallyRealStatement.lean#L17-L18

import Mathlib
import Definitions.hex_a1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierMemSchwartzTotallyReal
import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_a4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaar
import Definitions.hex_96.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversion
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelesHaarMeasureCovolumeOne
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
import Definitions.hex_b8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierMemSchwartzTotallyRealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicFourier_mem_schwartz_totallyReal : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ (κ : Type) [Fintype κ] [MeasurableSpace (κ → AF F)] [BorelSpace (κ → AF F)] (μ : Measure (κ → AF F)), μ.IsAddHaarMeasure → ∀ Φ ∈ schA F κ, (fun y : κ → AF F => ∫ x, Φ x * ψ (x ⬝ᵥ y) ∂μ) ∈ schA F κ := by sorry
