-- Prove2me | solution 2 for GlobalTheory.ThK.LemF.ConePass.linear_iterated_integral
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:19:19.63157+00:00
-- url     : https://prove2.me/submissions/63eb8cf8-72f2-418c-8c40-b0a66cf8ef4b

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_1f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartCaseB
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.ConePass
theorem _root_.solution {α β Y : Type} [MeasurableSpace α] [MeasurableSpace β] (μK : Measure α) (μ : Measure β)
    {N : ℕ} (f : Fin N → Y → ℂ) (c : Fin N → α → β → ℂ) (h1 : ∀ i k, Integrable (c i k) μ)
    (h2 : ∀ i, Integrable (fun k => ∫ t, c i k t ∂μ) μK) (g : α → β → Y → ℂ)
    (hg : ∀ k t y, g k t y = ∑ i, c i k t * f i y) (l : (Y → ℂ) →ₗ[ℂ] ℂ) :
    l (fun y => ∫ k, ∫ t, g k t y ∂μ ∂μK) = ∫ k, ∫ t, l (g k t) ∂μ ∂μK := by
  have inner : ∀ k (z : Fin N → ℂ), ∫ t, ∑ i, c i k t * z i ∂μ = ∑ i, (∫ t, c i k t ∂μ) * z i := by
    intro k z
    rw [MeasureTheory.integral_finset_sum _ (fun i _ => (h1 i k).mul_const (z i))]
    simp_rw [MeasureTheory.integral_mul_const]
  have outer : ∀ (z : Fin N → ℂ), ∫ k, ∫ t, ∑ i, c i k t * z i ∂μ ∂μK = ∑ i, (∫ k, ∫ t, c i k t ∂μ ∂μK) * z i := by
    intro z
    simp_rw [inner]
    rw [MeasureTheory.integral_finset_sum _ (fun i _ => (h2 i).mul_const (z i))]
    simp_rw [MeasureTheory.integral_mul_const]
  have hl : ∀ k t, l (g k t) = ∑ i, c i k t * l (f i) := by
    intro k t
    have : g k t = ∑ i, c i k t • f i := by funext y; simp [hg, Finset.sum_apply]
    rw [this, map_sum]; simp [map_smul]
  simp_rw [hl]
  rw [outer (fun i => l (f i))]
  have e1 : (fun y => ∫ k, ∫ t, g k t y ∂μ ∂μK) = ∑ i, (∫ k, ∫ t, c i k t ∂μ ∂μK) • f i := by
    funext y
    simp_rw [hg]
    rw [outer (fun i => f i y)]
    simp [Finset.sum_apply]
  rw [e1, map_sum]; simp [map_smul]
