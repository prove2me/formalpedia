-- Prove2me | Theorems.hex_06.hex_f1.Thm_GlobalTheory_ThKIsoSwap_rho_comm
-- name    : GlobalTheory.ThKIsoSwap.rho_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:59:52.540742+00:00
-- url     : https://prove2.me/theorems/06f12c1c-98b3-5226-b000-8e247aa8b42d
-- title:
--   Th KIso Swap: rho comm
-- statement:
--   The Th KIso Swap construction uses the rho comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationCompatibleLevi.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationCompatibleLevi.lean#L31-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_7c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenExtensionStatement
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLinearHeightFormStatement
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenLiftStatement
import Definitions.hex_c1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLevi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measUA
open GlobalTheory GlobalTheory.ThKIsoSwap

theorem GlobalTheory.ThKIsoSwap.rho_comm {R : Type} [CommRing R] [Invertible (2 : R)] {W : Type} [AddCommGroup W] [Module R W] {B : W → W → R}
    {κ : Type} [Fintype κ] (d : Darboux B κ) (ψ : AddChar R ℂ) (a b : W) (φ : (κ → R) → ℂ) :
    d.rho ψ a (d.rho ψ b φ) = ψ (B a b) • d.rho ψ b (d.rho ψ a φ) := by sorry
