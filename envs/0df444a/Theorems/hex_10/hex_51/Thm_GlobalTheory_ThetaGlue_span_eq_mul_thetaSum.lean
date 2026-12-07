-- Prove2me | Theorems.hex_10.hex_51.Thm_GlobalTheory_ThetaGlue_span_eq_mul_thetaSum
-- name    : GlobalTheory.ThetaGlue.span_eq_mul_thetaSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:48:12.267174+00:00
-- url     : https://prove2.me/theorems/1051593f-d7d3-538c-a02b-f282aef0a4b6
-- title:
--   Theta Glue: span eq mul theta Sum
-- statement:
--   The Theta Glue construction uses the span eq mul theta Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalSchwartz.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalSchwartz.lean#L45-L66

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_05.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledIntegralFiniteAdelePointsSubsetNhds
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_93.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledIntegralIndicatorSchwartzBruhatStatement
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumNeZeroIndicatorStatement
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantScaledLatticeStatement
import Definitions.hex_e1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCompactSupportFiniteSumStatement
import Definitions.hex_24.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaGlue

theorem GlobalTheory.ThetaGlue.span_eq_mul_thetaSum {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (L : ((κ → AF F) → ℂ) → ℂ) (hadd : ∀ Ψ ∈ schA F κ, ∀ Ψ' ∈ schA F κ, L (Ψ + Ψ') = L Ψ + L Ψ')
    (hsmul : ∀ c : ℂ, ∀ Ψ ∈ schA F κ, L (c • Ψ) = c * L Ψ) (c : ℂ) (S : Set ((κ → AF F) → ℂ))
    (hS : ∀ Ψ ∈ S, Ψ ∈ schA F κ ∧ L Ψ = c * thetaSum F Ψ) :
    ∀ Ψ ∈ Submodule.span ℂ S, Ψ ∈ schA F κ ∧ L Ψ = c * thetaSum F Ψ := by sorry
