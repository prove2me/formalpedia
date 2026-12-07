-- Prove2me | Theorems.hex_14.hex_1e.Thm_GlobalTheory_CuspCont_differentiableOn_integral_integral
-- name    : GlobalTheory.CuspCont.differentiableOn_integral_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:36:24.56571+00:00
-- url     : https://prove2.me/theorems/141eac9e-73be-5663-9d50-880bee7cded8
-- title:
--   Cusp Cont: differentiable On integral integral
-- statement:
--   The Cusp Cont construction uses the differentiable On integral integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinUnfoldingRapidDecay.lean#L60-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinUnfoldingRapidDecay.lean#L60-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_f9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinUnfoldingRapidDecay
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
noncomputable section
open GlobalTheory GlobalTheory.CuspCont
open Metric

theorem GlobalTheory.CuspCont.differentiableOn_integral_integral {X Y : Type} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure X) [IsFiniteMeasure ν] (μ : Measure Y) (φ : X → Y) (hφ : Continuous φ) (f : Y → ℂ) (hf : Continuous f)
    (Hf : ℂ → Y → Y → ℂ) {U : Set ℂ} (hU : IsOpen U) (hdiff : ∀ a b, DifferentiableOn ℂ (Hf · a b) U)
    (hcont : ∀ s ∈ U, Continuous fun p : Y × Y => Hf s p.1 p.2) (B : Y → ℝ) (hB : Integrable B μ)
    (hnorm : ∀ s ∈ U, ∀ x y, ‖f y * Hf s (φ x) y‖ ≤ B y) :
    DifferentiableOn ℂ (fun s => ∫ x, ∫ y, f y * Hf s (φ x) y ∂μ ∂ν) U := by sorry
