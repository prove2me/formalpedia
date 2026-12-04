-- Prove2me | solution 1 for Formalism.L2.S.Pv.HaarSubS.eq_smul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:55.769761+00:00
-- url     : https://prove2.me/submissions/2248d5d9-8017-45eb-b469-e7052f194a3b

import Mathlib
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_a2.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSH
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Pointwise
namespace Formalism.L2.S.Pv.HaarSubS
section Abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
private theorem lintegral_comp_of_map_eq {μ : Measure G} {φ : G → G} {g : G → ℝ≥0∞} (hφ : Measurable φ) (hμ : μ.map φ = μ)
    (hg : Measurable g) : ∫⁻ x, g (φ x) ∂μ = ∫⁻ x, g x ∂μ := by
  conv_rhs => rw [← hμ]
  rw [lintegral_map hg hφ]
end Abs
section Glob
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Glob
end Formalism.L2.S.Pv.HaarSubS
end
end

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.S.Pv.HaarSubS
theorem _root_.solution {H : Set G} (hHm : MeasurableSet H) (hinvH : ∀ h ∈ H, h⁻¹ ∈ H) {μ ν : Measure G}
    [SFinite μ] [IsProbabilityMeasure ν] (hμc : μ Hᶜ = 0) (hμl : ∀ h ∈ H, μ.map (fun x => h * x) = μ)
    (hνc : ν Hᶜ = 0) (hνl : ∀ h ∈ H, ν.map (fun x => h * x) = ν) :
    μ = μ Set.univ • ν.map (fun x => x⁻¹) := by
  have hae_ν : ∀ᵐ y ∂ν, y ∈ H := (ae_iff (p := fun a => a ∈ H)).mpr hνc
  have hae_μ : ∀ᵐ x ∂μ, x ∈ H := (ae_iff (p := fun a => a ∈ H)).mpr hμc
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (Function.uncurry fun y x => f (y⁻¹ * x)) :=
    hf.comp (measurable_fst.inv.mul measurable_snd)
  rw [lintegral_smul_measure, lintegral_map hf (measurable_inv : Measurable fun x : G => x⁻¹)]
  calc ∫⁻ x, f x ∂μ = ∫⁻ y, ∫⁻ x, f x ∂μ ∂ν := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ y, ∫⁻ x, f (y⁻¹ * x) ∂μ ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hae_ν] with y hy
        exact (lintegral_comp_of_map_eq (φ := fun x => y⁻¹ * x) (g := f) (measurable_const_mul _)
          (hμl _ (hinvH y hy)) hf).symm
    _ = ∫⁻ x, ∫⁻ y, f (y⁻¹ * x) ∂ν ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, f y⁻¹ ∂ν ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hae_μ] with x hx
        calc ∫⁻ y, f (y⁻¹ * x) ∂ν = ∫⁻ z, f ((x * z)⁻¹ * x) ∂ν :=
              (lintegral_comp_of_map_eq (φ := fun z => x * z) (g := fun y => f (y⁻¹ * x)) (measurable_const_mul x)
                (hνl x hx) (hf.comp (measurable_inv.mul_const x))).symm
          _ = ∫⁻ z, f z⁻¹ ∂ν := lintegral_congr fun z => by rw [show (x * z)⁻¹ * x = z⁻¹ by group]
    _ = μ Set.univ * ∫⁻ y, f y⁻¹ ∂ν := by rw [lintegral_const, mul_comm]
end Formalism.L2.S.Pv.HaarSubS
