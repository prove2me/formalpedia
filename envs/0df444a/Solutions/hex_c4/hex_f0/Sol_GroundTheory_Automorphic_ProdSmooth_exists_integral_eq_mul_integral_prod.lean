-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.exists_integral_eq_mul_integral_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:34:42.27531+00:00
-- url     : https://prove2.me/submissions/b8c5c700-9ede-4019-8550-b396d3b0cf14

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_0c.hex_2e.Thm_GroundTheory_Automorphic_ProdSmooth_secondCountableTopology_right
import Theorems.hex_9a.hex_f2.Thm_GroundTheory_Automorphic_ProdSmooth_locallyCompactSpace_left
import Theorems.hex_9e.hex_37.Thm_GroundTheory_Automorphic_ProdSmooth_locallyCompactSpace_right
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_a4.hex_79.Thm_GroundTheory_Automorphic_secondCountableTopology_subgroup_units
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
namespace GroundTheory.Automorphic.ProdSmooth
theorem _root_.solution (e : G ≃ₜ* A × B) (μ : Measure G) [μ.IsHaarMeasure]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure] :
    ∃ c : NNReal, c ≠ 0 ∧ ∀ F : G → ℂ,
      ∫ x, F x ∂μ = (c : ℂ) * ∫ p, F (e.symm p) ∂(μA.prod μB) := by
  have : SecondCountableTopology A := secondCountableTopology_subgroup_units A
  have : SecondCountableTopology B := secondCountableTopology_right e
  have : LocallyCompactSpace A := locallyCompactSpace_left e
  have : LocallyCompactSpace B := locallyCompactSpace_right e
  obtain ⟨c, hc0, hν⟩ : ∃ c : NNReal, c ≠ 0 ∧ μ.map e = c • μA.prod μB :=
    ⟨_, (haarScalarFactor_pos_of_isHaarMeasure _ _).ne', isMulLeftInvariant_eq_smul _ _⟩
  refine ⟨c, hc0, fun F => ?_⟩
  have h1 : ∫ x, F x ∂μ = ∫ p, F (e.symm p) ∂(μ.map e) := by
    have := integral_map_equiv e.toHomeomorph.toMeasurableEquiv (fun p => F (e.symm p)) (μ := μ)
    rw [show (⇑e.toHomeomorph.toMeasurableEquiv : G → A × B) = ⇑e from rfl] at this
    rw [this]
    simp
  rw [h1, hν, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end GroundTheory.Automorphic.ProdSmooth
