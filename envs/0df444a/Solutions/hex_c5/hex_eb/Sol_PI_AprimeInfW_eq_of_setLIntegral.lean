-- Prove2me | solution 1 for PI.AprimeInfW.eq_of_setLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:49.199349+00:00
-- url     : https://prove2.me/submissions/11739b50-4545-4fb8-9ba2-0b6edca9c4d9

import Mathlib
import Definitions.hex_7e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushCut
import Definitions.hex_b6.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstCut
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [ν.IsOpenPosMeasure] {x : Y} {Ω V : Set Y} (hΩ : Ω ∈ 𝓝 x) (hV : V ∈ 𝓝 x) (hVf : ν V < ⊤)
    {f₁ f₂ : Y → ENNReal} (h₁ : ContinuousAt f₁ x) (h₂ : ContinuousAt f₂ x)
    (h : ∀ S ⊆ Ω, MeasurableSet S → ∫⁻ y in S, f₁ y ∂ν = ∫⁻ y in S, f₂ y ∂ν) : f₁ x = f₂ x := by
  have key : ∀ g₁ g₂ : Y → ENNReal, ContinuousAt g₁ x → ContinuousAt g₂ x →
      (∀ S ⊆ Ω, MeasurableSet S → ∫⁻ y in S, g₁ y ∂ν = ∫⁻ y in S, g₂ y ∂ν) → ¬ g₁ x < g₂ x := by
    intro g₁ g₂ c₁ c₂ hS hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    obtain ⟨d, hd1, hd2⟩ := exists_between hc2
    have e1 : g₁ ⁻¹' Set.Iio c ∈ 𝓝 x := c₁ (Iio_mem_nhds hc1)
    have e2 : g₂ ⁻¹' Set.Ioi d ∈ 𝓝 x := c₂ (Ioi_mem_nhds hd2)
    obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hΩ hV) (inter_mem e1 e2))
    have hUm : MeasurableSet U := hUo.measurableSet
    have hpos : ν U ≠ 0 := (hUo.measure_pos ν ⟨x, hxU⟩).ne'
    have hfin : ν U ≠ ⊤ := (lt_of_le_of_lt (measure_mono fun y hy => (hUsub hy).1.2) hVf).ne
    have le1 : ∫⁻ y in U, g₁ y ∂ν ≤ ∫⁻ _ in U, c ∂ν :=
      lintegral_mono_ae ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun y hy => le_of_lt (hUsub hy).2.1))
    have le2 : ∫⁻ _ in U, d ∂ν ≤ ∫⁻ y in U, g₂ y ∂ν :=
      lintegral_mono_ae ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun y hy => le_of_lt (hUsub hy).2.2))
    rw [setLIntegral_const] at le1 le2
    have hcd : c * ν U < d * ν U := ENNReal.mul_left_strictMono hpos hfin hd1
    have hSU := hS U (fun y hy => (hUsub hy).1.1) hUm
    exact absurd (le2.trans ((le_of_eq hSU.symm).trans le1)) (not_le.2 hcd)
  rcases lt_trichotomy (f₁ x) (f₂ x) with hl | he | hg
  · exact absurd hl (key f₁ f₂ h₁ h₂ h)
  · exact he
  · exact absurd hg (key f₂ f₁ h₂ h₁ fun S hS hm => (h S hS hm).symm)
end PI.AprimeInfW
