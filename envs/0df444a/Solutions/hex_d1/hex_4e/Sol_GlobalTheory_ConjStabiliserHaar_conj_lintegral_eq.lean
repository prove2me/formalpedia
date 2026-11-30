-- Prove2me | solution 1 for GlobalTheory.ConjStabiliserHaar.conj_lintegral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:37:07.814128+00:00
-- url     : https://prove2.me/submissions/70864850-264a-4f21-bb31-89dbc2330e07

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlac
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibreStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureUnitriangularInvariantStatement
import Definitions.hex_84.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimilitudeConjPreservesUnitaryHaarAtFinitePlace
import Theorems.hex_df.hex_40.Thm_GlobalTheory_ConjStabiliserHaar_conj_map_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ConjStabiliserHaar
variable {G X : Type} [Group G] [MulAction G X]
variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
namespace GlobalTheory.ConjStabiliserHaar
theorem _root_.solution (x0 : X) (hcl : IsClosed (MulAction.stabilizer G x0 : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] (ρ : Measure X)
    (μ1 : Measure (MulAction.stabilizer G x0)) (hμ1 : μ1.IsHaarMeasure)
    (hw : ∀ f : G → ℝ≥0∞, Measurable f → ∀ sec : X → G,
      (∀ y, (∃ g : G, g • x0 = y) → sec y • x0 = y) →
      ∫⁻ g, f g ∂μG = ∫⁻ y, ∫⁻ h', f (sec y * (h' : G)) ∂μ1 ∂ρ)
    (R : X ≃ᵐ X) (hR : ∀ (g : G) (x : X), R (g • x) = g • R x) (hρ : ρ.map R = ρ)
    (s : G) (hs : s • x0 = R x0)
    (μ0 : Measure (MulAction.stabilizer G x0)) (hμ0 : μ0.IsHaarMeasure)
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ h : MulAction.stabilizer G x0, f (s * (h : G) * s⁻¹) ∂μ0 =
      ∫⁻ h : MulAction.stabilizer G x0, f (h : G) ∂μ0 := by
  haveI := hμ1
  haveI := hμ0
  haveI : LocallyCompactSpace (MulAction.stabilizer G x0) :=
    hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (MulAction.stabilizer G x0) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have h1 : ∀ h ∈ MulAction.stabilizer G x0, s⁻¹ * h * s ∈ MulAction.stabilizer G x0 := by
    intro h hh
    rw [MulAction.mem_stabilizer_iff] at hh ⊢
    rw [mul_smul, mul_smul, hs, ← hR, hh, ← hs, inv_smul_smul]
  have h2 : ∀ h ∈ MulAction.stabilizer G x0, s * h * s⁻¹ ∈ MulAction.stabilizer G x0 := by
    intro h hh
    rw [MulAction.mem_stabilizer_iff] at hh ⊢
    apply R.injective
    rw [hR, ← hs, mul_smul, mul_smul, inv_smul_smul, hh]
  have hmap := conj_map_eq x0 hcl μG ρ μ1 hw R hR hρ s hs h1 h2
  have hc : μ0 = Measure.haarScalarFactor μ0 μ1 • μ1 := Measure.isMulLeftInvariant_eq_smul _ _
  have hm : Measurable (fun h : MulAction.stabilizer G x0 => f (s * (h : G) * s⁻¹)) :=
    hf.comp (((measurable_const_mul s).comp measurable_subtype_coe).mul_const _)
  have hec : Continuous (conjInv x0 s h1 h2) := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  have h3 : ∫⁻ h : MulAction.stabilizer G x0, f (s * (h : G) * s⁻¹) ∂μ1 =
      ∫⁻ h : MulAction.stabilizer G x0, f (h : G) ∂μ1 := by
    conv_lhs => rw [← hmap]
    rw [lintegral_map hm hec.measurable]
    refine lintegral_congr fun h => ?_
    congr 1
    show s * (s⁻¹ * (h : G) * s) * s⁻¹ = _
    group
  rw [hc, lintegral_smul_measure, lintegral_smul_measure, h3]
end GlobalTheory.ConjStabiliserHaar
