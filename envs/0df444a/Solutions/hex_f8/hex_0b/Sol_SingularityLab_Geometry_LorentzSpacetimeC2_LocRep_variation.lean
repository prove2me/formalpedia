-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:19:51.644745+00:00
-- url     : https://prove2.me/submissions/03810ab8-d977-4858-9f64-4afd6ca76bb1

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_fb.hex_53.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_outFlow
import Theorems.hex_ff.hex_51.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isJacobiAlong_congr_curve
import Theorems.hex_09.hex_38.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_variationJacobi_of_flow

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
private theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}





















end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold



section Glue





variable {α β : Type*}



end Glue





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_congr {e : OpenPartialHomeomorph X E} {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) : rep e γ V =ᶠ[𝓝 t] rep e γ W :=
  h.mono fun s hs => by simp only [rep, hs]



namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)
























































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

/-- `covD` depends only on the germs of the curve and of the field. -/
private theorem covD_congr₂ {M : LorentzMetricC2 E} {γ₁ γ₂ V₁ V₂ : ℝ → E} {t : ℝ}
    (hγ : γ₁ =ᶠ[𝓝 t] γ₂) (hV : V₁ =ᶠ[𝓝 t] V₂) : M.covD γ₁ V₁ t = M.covD γ₂ V₂ t := by
  simp only [covD, hγ.deriv_eq, hγ.self_of_nhds, hV.deriv_eq, hV.self_of_nhds]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























private theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetricC2.covD_congr (rep_congr h)

private theorem covDA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V =ᶠ[𝓝 t] S.covDA γ W :=
  h.eventuallyEq_nhds.mono fun _ hs => S.covDA_congr hs

private theorem alongDiffAt_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ W t :=
  hV.congr_of_eventuallyEq (rep_congr h).symm





































private theorem JacobiAt.congr {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ} (h : J =ᶠ[𝓝 t] J')
    (hJ : S.JacobiAt γ J t) : S.JacobiAt γ J' t := by
  have hc := S.covDA_eventuallyEq (γ := γ) h
  refine ⟨⟨alongDiffAt_congr h hJ.1.1, alongDiffAt_congr hc hJ.1.2⟩, ?_⟩
  rw [← S.covDA_congr hc, show S.riemA γ J' (vel γ) (vel γ) t = S.riemA γ J (vel γ) (vel γ) t by
    simp only [riemA, h.self_of_nhds]]
  exact hJ.2

















end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}



private theorem covDA_congr_curve {γ γ' : ℝ → X} {V : ℝ → E} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    S.covDA γ V t = S.covDA γ' V t := by
  have h0 : γ t = γ' t := h.self_of_nhds
  simp only [covDA, h0]
  refine LorentzMetricC2.covD_congr₂ ?_ ?_
  · filter_upwards [h] with s hs; rw [hs]
  · filter_upwards [h] with s hs; simp only [rep, hs]



private theorem vel_congr_curve {γ γ' : ℝ → X} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    vel (E := E) γ t = vel γ' t := by
  have h0 : γ t = γ' t := h.self_of_nhds
  simp only [vel, h0]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [h] with s hs; rw [hs]











variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₀ ε : ℝ} {V : Set (E × E)}
  {Φ : ℝ × (E × E) → E × E}













end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ}



/-- **Actual variation at one time in one output chart.** -/
private theorem LocRep.__p2m_sourceProof_3997b5ce45f1eb88 {t₁ : ℝ} {z₁ : E × E} (hL : S.LocRep e₀ t₀ t₁ z₁)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hs : S.famC e₀ t₀ z₁ t₁ ∈ e.source)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ))
    (hzc0 : zc 0 = z₁) :
    S.JacobiAt (S.famC e₀ t₀ z₁) (varField fun s => S.famC e₀ t₀ (zc s)) t₁ ∧
    HasDerivAt (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁)
      (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)) 0 ∧
    rep e (S.famC e₀ t₀ z₁) (varField fun s => S.famC e₀ t₀ (zc s)) t₁ =
      (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)).1 ∧
    rep e (S.famC e₀ t₀ z₁)
        (S.covDA (S.famC e₀ t₀ z₁) (varField fun s => S.famC e₀ t₀ (zc s))) t₁ =
      (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)).2 +
        (S.metric e he).Γ (phaseRead e (S.famC e₀ t₀) z₁ t₁).1
          (phaseRead e (S.famC e₀ t₀) z₁ t₁).2
          (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)).1 := by
  subst hzc0
  obtain ⟨ε', W', Φ', κ, U', hΦ', hY, hY0, hYd, hκ, hκε, hU', hz₁U', hwC, hrep⟩ :=
    hL.outFlow he hs
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hzcc : ContinuousAt zc 0 := hzc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0δ)
  obtain ⟨δ', hδ', hle, hδ'U⟩ : ∃ δ' > (0 : ℝ), δ' ≤ δ ∧ ∀ s ∈ Ioo (-δ') δ', zc s ∈ U' := by
    have hN : zc ⁻¹' U' ∈ 𝓝 (0 : ℝ) := hzcc.preimage_mem_nhds (hU'.mem_nhds hz₁U')
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨min r δ, lt_min hr hδ, min_le_right _ _, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left r δ]
  have hzc'W : ∀ s ∈ Ioo (-δ') δ', phaseRead e (S.famC e₀ t₀) (zc s) t₁ ∈ W' :=
    fun s hs => (hrep (zc s) (hδ'U s hs)).1
  have hzc'C : ContDiffOn ℝ 1 (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁) (Ioo (-δ') δ') :=
    hwC.comp (hzc.mono (Ioo_subset_Ioo (by linarith) hle)) fun s hs => hδ'U s hs
  obtain ⟨-, hjac, -, hrep0, hcov0, -⟩ :=
    variationJacobi_of_flow (S := S) hΦ' hY hY0 hYd hδ' hzc'W hzc'C
  have ht₁K : t₁ ∈ Ioo (t₁ - κ) (t₁ + κ) := ⟨by linarith, by linarith⟩
  have hKsub : Ioo (t₁ - κ) (t₁ + κ) ⊆ Ioo (t₁ - ε') (t₁ + ε') :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have h0δ' : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨by linarith, hδ'⟩
  have hFG : ∀ s ∈ Ioo (-δ') δ', ∀ τ ∈ Ioo (t₁ - κ) (t₁ + κ),
      S.famC e₀ t₀ (zc s) τ = phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁) τ :=
    fun s hs τ hτ => ((hrep (zc s) (hδ'U s hs)).2 τ hτ).2.2.2
  have hvar : ∀ τ ∈ Ioo (t₁ - κ) (t₁ + κ),
      varField (E := E) (fun s => S.famC e₀ t₀ (zc s)) τ =
        varField (fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁)) τ := by
    intro τ hτ
    show vel (E := E) (fun s => S.famC e₀ t₀ (zc s) τ) 0 =
      vel (fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁) τ) 0
    exact vel_congr_curve
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0δ') fun s hs => hFG s hs τ hτ)
  have hcur : EqOn (phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁))
      (S.famC e₀ t₀ (zc 0)) (Ioo (t₁ - κ) (t₁ + κ)) := fun τ hτ =>
    (hFG 0 h0δ' τ hτ).symm
  have hcurev : phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁) =ᶠ[𝓝 t₁]
      S.famC e₀ t₀ (zc 0) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₁K) hcur
  have hvarev : (varField fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁))
      =ᶠ[𝓝 t₁] (varField fun s => S.famC e₀ t₀ (zc s)) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₁K) fun τ hτ => (hvar τ hτ).symm
  have hjacK : S.IsJacobiAlong (S.famC e₀ t₀ (zc 0))
      (varField fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁))
      (Ioo (t₁ - κ) (t₁ + κ)) :=
    isJacobiAlong_congr_curve isOpen_Ioo hcur fun τ hτ => hjac τ (hKsub hτ)
  have hz1d : HasFDerivAt (fun z => phaseRead e (S.famC e₀ t₀) z t₁)
      (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) (zc 0)) (zc 0) :=
    ((hwC.contDiffAt (hU'.mem_nhds hz₁U')).differentiableAt (by norm_num)).hasFDerivAt
  have hzcd : HasDerivAt zc (deriv zc 0) 0 :=
    ((hzc.contDiffAt (isOpen_Ioo.mem_nhds h0δ)).differentiableAt (by norm_num)).hasDerivAt
  have hcomp : HasDerivAt (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁)
      (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) (zc 0) (deriv zc 0)) 0 :=
    hz1d.comp_hasDerivAt 0 hzcd
  have hd' : deriv (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁) 0 =
      fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) (zc 0) (deriv zc 0) := hcomp.deriv
  have hpt : phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁) t₁ =
      S.famC e₀ t₀ (zc 0) t₁ := hcur ht₁K
  refine ⟨JacobiAt.congr S hvarev (hjacK t₁ ht₁K), hcomp, ?_, ?_⟩
  · have h := hrep0
    rw [hd'] at h
    simp only [rep] at h ⊢
    rw [hvar t₁ ht₁K, ← hpt]
    exact h

  · have hcov : S.covDA (S.famC e₀ t₀ (zc 0)) (varField fun s => S.famC e₀ t₀ (zc s)) t₁ =
        S.covDA (phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁))
          (varField fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁)) t₁ := by
      rw [covDA_congr_curve hcurev.symm, S.covDA_congr hvarev.symm]
    have h := hcov0
    rw [hd'] at h
    simp only [rep] at h ⊢
    rw [hcov, ← hpt]
    exact h













end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.__p2m_sourceProof_3997b5ce45f1eb88) := @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.__p2m_sourceProof_3997b5ce45f1eb88
