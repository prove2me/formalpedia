-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_eq_conv_of_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:33.123845+00:00
-- url     : https://prove2.me/submissions/519b7cd8-998b-486b-85fa-30898c99982e

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_7f.hex_ac.Thm_GroundTheory_Automorphic_conv_indicatorOne
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_e3.hex_8a.Thm_GroundTheory_Automorphic_exists_forall_mul_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply

set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
variable [TotallyDisconnectedSpace G]
namespace GroundTheory.Automorphic
theorem _root_.solution [μ.IsOpenPosMeasure]
    (f : CompactlySupportedContinuousMap G ℂ) (hf : IsLocallyConstant (f : G → ℂ)) :
    ∃ f₁ f₂ : CompactlySupportedContinuousMap G ℂ, f = conv μ f₁ f₂ := by
  have hmem : (f : G → ℂ) ∈ locallyConstantCompactSupport G ℂ ℂ := ⟨hf, f.hasCompactSupport⟩
  obtain ⟨K, hKc, hK⟩ := exists_forall_mul_right hmem
  have hpos : 0 < μ.real (K : Set G) :=
    ENNReal.toReal_pos (K.isOpen.measure_pos μ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne
  set c : ℂ := (((μ.real (K : Set G))⁻¹ : ℝ) : ℂ)
  refine ⟨c • f, indicatorOne K hKc, ?_⟩
  ext x
  rw [conv_indicatorOne μ K hKc (c • f) (fun g k hk => by
    simp only [CompactlySupportedContinuousMap.smul_apply, hK g k hk]) x]
  simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, c]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
end GroundTheory.Automorphic
