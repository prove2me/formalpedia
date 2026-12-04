-- Prove2me | solution 1 for PI.AprimeInfW.polar_local_of_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:06:17.575187+00:00
-- url     : https://prove2.me/submissions/319c067c-9a85-40c9-9325-5605cc841500

import Mathlib
import Definitions.hex_f1.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SqChartCore
import Definitions.hex_74.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarLocalOfAction
import Theorems.hex_f5.hex_ee.Thm_PI_AprimeInfW_isOpen_ne_zero_top
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_08.hex_16.Thm_PI_AprimeInfW_sqChart_holds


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
theorem _root_.solution (hK : KPos) (h2 : OrbCont) (h4 : JacOneC) : PolarLoc := by
  intro D X u' ψ hT μinf νinf fibInf hP
  obtain ⟨Ω, a, hC⟩ := sqChart_holds X u' ψ hT μinf νinf fibInf hP
  obtain ⟨Ω₁, hΩ₁, hΩ₁n, c, hcc, hc⟩ := h2 X u' ψ hT μinf νinf fibInf hP Ω a hC
  have hK0 : 0 < KVal X u' := hK X u' ψ hT μinf νinf fibInf hP
  have hc0 : c (TI X u' hT) = (ENNReal.ofReal (KVal X u'))⁻¹ :=
    h4 X u' ψ hT μinf νinf fibInf hP Ω a hC Ω₁ hΩ₁ hΩ₁n c hcc hc
  have hne0 : c (TI X u' hT) ≠ 0 := by rw [hc0]; exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hneT : c (TI X u' hT) ≠ ⊤ := by rw [hc0]; exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hK0).ne'
  have hN : c ⁻¹' ({0}ᶜ ∩ {⊤}ᶜ) ∈ 𝓝 (TI X u' hT) :=
    hcc (isOpen_ne_zero_top.mem_nhds ⟨Set.mem_compl_singleton_iff.2 hne0, Set.mem_compl_singleton_iff.2 hneT⟩)
  refine ⟨Ω₁ ∩ c ⁻¹' ({0}ᶜ ∩ {⊤}ᶜ), a, fun T => ((c T)⁻¹).toReal, inter_mem hΩ₁n hN, hC.2.1, hC.2.2.1,
    ?_, ?_, ?_⟩
  · show ((c (TI X u' hT))⁻¹).toReal = KVal X u'
    rw [hc0, inv_inv, ENNReal.toReal_ofReal hK0.le]
  · have ht : (c (TI X u' hT))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hne0
    have hinv : ContinuousAt (fun T => (c T)⁻¹) (TI X u' hT) := ENNReal.tendsto_inv_iff.2 hcc
    exact ContinuousAt.comp (g := ENNReal.toReal) (f := fun T => (c T)⁻¹) (ENNReal.continuousAt_toReal ht) hinv
  · intro φ hφ S hS hSm
    rw [hc φ hφ S (hS.trans Set.inter_subset_left) hSm]
    refine setLIntegral_congr_fun hSm ?_
    intro T hTS
    have hT2 := (hS hTS).2
    have h0 : c T ≠ 0 := Set.mem_compl_singleton_iff.1 hT2.1
    show c T * _ = (ENNReal.ofReal ((c T)⁻¹).toReal)⁻¹ * _
    rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 h0), inv_inv]
end PI.AprimeInfW
