-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:17:54.411657+00:00
-- url     : https://prove2.me/submissions/2223b99d-a6c4-4c17-b7c2-a6a45bfa6613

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
import Theorems.hex_49.hex_19.Thm_SingularityLab_Analysis_exists_c1_flow
import Theorems.hex_7f.hex_f8.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_continuousAt
import Theorems.hex_fb.hex_53.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_outFlow
import Theorems.hex_f3.hex_4f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_read
import Theorems.hex_41.hex_cd.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_locRep_along
import Theorems.hex_24.hex_54.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_phaseRead_transition
import Theorems.hex_b8.hex_f1.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rep_of_flow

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)





variable {M}





variable (M)



/-- **The actual spray is `C¹` on `U × E`.** -/
private theorem contDiffOn_geodesicField : ContDiffOn ℝ 1 M.geodesicField (M.U ×ˢ univ) :=
  fun _ hq => (M.contDiffAt_geodesicField hq.1).contDiffWithinAt



variable {M}







variable (M)



end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasDerivAt_prod_fst {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).1) σ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

private theorem hasDerivAt_prod_snd {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).2) σ'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

private theorem isOpen_phaseDom : IsOpen M.phaseDom := M.isOpen_U.prod isOpen_univ



/-- The position of an actual spray solution is an actual geodesic, with velocity its derivative. -/
private theorem isGeodesic_of_spray {σ : ℝ → E × E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIn : I.Nonempty) (hmem : ∀ t ∈ I, σ t ∈ M.phaseDom)
    (hσ : ∀ t ∈ I, HasDerivAt σ (M.geodesicField (σ t)) t) :
    M.IsGeodesic (fun t => (σ t).1) I ∧ ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := by
  have hd : ∀ t ∈ I, HasDerivAt (fun τ => (σ τ).1) (σ t).2 t := fun t ht =>
    hasDerivAt_prod_fst (hσ t ht)
  have hderiv : ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := fun t ht => (hd t ht).deriv
  refine ⟨⟨hI, hIc, hIn, fun t ht => (hmem t ht).1, fun t ht => by rw [hderiv t ht]; exact hd t ht,
    fun t ht => ?_⟩, hderiv⟩
  have hev : deriv (fun τ => (σ τ).1) =ᶠ[𝓝 t] fun τ => (σ τ).2 :=
    Filter.mem_of_superset (hI.mem_nhds ht) hderiv
  rw [hderiv t ht]
  exact (hasDerivAt_prod_snd (hσ t ht)).congr_of_eventuallyEq hev

/-- **The common local `C¹` phase flow** of the actual spray, with uniqueness, geodesic
positions, the actual initial-value derivative and its variational equation, and the joint
derivative. -/
private theorem exists_localPhaseFlow (t₀ : ℝ) {z₀ : E × E} (hz₀ : z₀ ∈ M.phaseDom) :
    ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      M.IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
      (∀ z ∈ V, ∀ (σ : ℝ → E × E) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
        σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (M.geodesicField (σ t)) t) →
        EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ z ∈ V, M.IsGeodesic (fun t => (Φ (t, z)).1) (Ioo (t₀ - ε) (t₀ + ε)) ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv (fun τ => (Φ (τ, z)).1) t = (Φ (t, z)).2) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z) ∧
      ContinuousOn (fun p : ℝ × (E × E) => initDeriv Φ p.1 p.2) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E)) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
        HasDerivAt (fun τ => initDeriv Φ τ z h)
          (fderiv ℝ M.geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t) ∧
      (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
        ∀ (δ : ℝ) (h : E × E),
          fderiv ℝ Φ p (δ, h) = δ • M.geodesicField (Φ p) + initDeriv Φ p.1 p.2 h) := by
  obtain ⟨ε, hε, V, hV, hz₀V, hVW, Φ, h0, hode, hc1, huniq, hY, hYc, hY0, hYd, hJ⟩ :=
    Analysis.exists_c1_flow M.isOpen_phaseDom M.contDiffOn_geodesicField hz₀ t₀
  refine ⟨ε, V, Φ, ⟨hε, hV, hVW, h0, fun z hz t ht => (hode z hz t ht).1,
    fun z hz t ht => (hode z hz t ht).2, hc1⟩, hz₀V, huniq, fun z hz => ?_, hY, hYc, hY0, hYd, hJ⟩
  exact M.isGeodesic_of_spray isOpen_Ioo isPreconnected_Ioo ⟨t₀, by constructor <;> linarith⟩
    (fun t ht => (hode z hz t ht).1) (fun t ht => (hode z hz t ht).2)



variable {M}



end LorentzMetricC2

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







private theorem vel_congr_curve {γ γ' : ℝ → X} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    vel (E := E) γ t = vel γ' t := by
  have h0 : γ t = γ' t := h.self_of_nhds
  simp only [vel, h0]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [h] with s hs; rw [hs]











variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₀ ε : ℝ} {V : Set (E × E)}
  {Φ : ℝ × (E × E) → E × E}

private theorem mem_target_of_flow (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ) {z : E × E}
    (hz : z ∈ V) {t : ℝ} (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) : (Φ (t, z)).1 ∈ e.target := by
  have h := (hΦ.mem z hz t ht).1
  rwa [S.domain e he] at h

private theorem phaseCurve_mem (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ) {z : E × E} (hz : z ∈ V)
    {t : ℝ} (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
    phaseCurve e Φ z t ∈ e.source ∧ e (phaseCurve e Φ z t) = (Φ (t, z)).1 :=
  ⟨e.map_target (mem_target_of_flow hΦ hz ht), e.right_inv (mem_target_of_flow hΦ hz ht)⟩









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

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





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

/-- Phase readings only depend on the germ of the curve. -/
private theorem phaseRead_congr_nhds {P P' : Type*} {C : P → ℝ → X} {C' : P' → ℝ → X} {q : P} {q' : P'}
    {t : ℝ} (e' : OpenPartialHomeomorph X E) (h : C q =ᶠ[𝓝 t] C' q') :
    phaseRead e' C q t = phaseRead e' C' q' t := by
  have h' : (fun τ => e' (C q τ)) =ᶠ[𝓝 t] fun τ => e' (C' q' τ) :=
    h.mono fun τ hτ => congrArg e' hτ

  simp only [phaseRead, h.self_of_nhds, h'.deriv_eq]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) (e₀ : OpenPartialHomeomorph X E) (t₀ : ℝ)







variable {S e₀ t₀}

private theorem famC_spec (z : E × E) :
    t₀ ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z t₀ = e₀.symm z.1 ∧
    vel (E := E) (S.famC e₀ t₀ z) t₀ = trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2 ∧
    S.IsSpacetimeGeodesic (S.famC e₀ t₀ z) (S.domC e₀ t₀ z) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = e₀.symm z.1 →
      vel (E := E) γ' t₀ = trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2 →
      J ⊆ S.domC e₀ t₀ z ∧ EqOn γ' (S.famC e₀ t₀ z) J := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    S.maxGeo_spec (e₀.symm z.1) (trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2) t₀
  exact ⟨h1, h2, h3, h4.1, h5⟩

private theorem LocRep.box {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ∃ (a b : ℝ) (U : Set (E × E)), t₁ ∈ Ioo a b ∧ IsOpen U ∧ z₁ ∈ U ∧
      ∀ t ∈ Ioo a b, ∀ z ∈ U, S.LocRep e₀ t₀ t z := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact ⟨t₂ - ε, t₂ + ε, U, ht₁, hU, hz₁, fun t ht z hz =>
    ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht, hU, hz, hw, hwW, hrep⟩⟩

private theorem LocRep.eventually {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ∀ᶠ p in 𝓝 ((t₁, z₁) : ℝ × (E × E)), S.LocRep e₀ t₀ p.1 p.2 := by
  obtain ⟨a, b, U, ht, hU, hz, hall⟩ := h.box
  filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (hU.mem_nhds hz)] with p hp
  exact hall p.1 hp.1 p.2 hp.2

private theorem LocRep.mem_dom {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    t₁ ∈ S.domC e₀ t₀ z₁ := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact (hrep z₁ hz₁).1 ht₁











private theorem LocRep.of_flow {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T' ε : ℝ}
    {W : Set (E × E)} {Ψ : ℝ × (E × E) → E × E} (hΨ : (S.metric e he).IsC1PhaseFlow T' ε W Ψ)
    {U : Set (E × E)} (hU : IsOpen U) {w : E × E → E × E} (hw : ContDiffOn ℝ 1 w U)
    (hwW : MapsTo w U W)
    (hdat : ∀ z ∈ U, T' ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z T' = e.symm (w z).1 ∧
      vel (E := E) (S.famC e₀ t₀ z) T' =
        trD e (chartAt E (e.symm (w z).1)) (e.symm (w z).1) (w z).2)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (T' - ε) (T' + ε)) {z₁ : E × E} (hz₁ : z₁ ∈ U) :
    S.LocRep e₀ t₀ t₁ z₁ :=
  ⟨e, he, T', ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, rep_of_flow he hΨ hwW hdat⟩

/-- **Base box at `t₀`** in the input chart `e₀` (identity data map). -/
private theorem locRep_base (he₀ : e₀ ∈ atlas E X) {z₀ : E × E} (hz₀ : z₀.1 ∈ e₀.target) :
    ∃ (ε : ℝ) (V₀ : Set (E × E)) (Φ₀ : ℝ × (E × E) → E × E),
      (S.metric e₀ he₀).IsC1PhaseFlow t₀ ε V₀ Φ₀ ∧ z₀ ∈ V₀ ∧
      ∀ z ∈ V₀, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), S.LocRep e₀ t₀ t z ∧
        S.famC e₀ t₀ z t = phaseCurve e₀ Φ₀ z t := by
  have hz : z₀ ∈ (S.metric e₀ he₀).phaseDom := ⟨by rw [S.domain]; exact hz₀, mem_univ _⟩
  obtain ⟨ε, V₀, Φ₀, hΦ, hz₀V, -⟩ := (S.metric e₀ he₀).exists_localPhaseFlow t₀ hz
  have hdat : ∀ z ∈ V₀, t₀ ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z t₀ = e₀.symm (id z).1 ∧
      vel (E := E) (S.famC e₀ t₀ z) t₀ =
        trD e₀ (chartAt E (e₀.symm (id z).1)) (e₀.symm (id z).1) (id z).2 := fun z _ =>
    ⟨(famC_spec z).1, (famC_spec z).2.1, (famC_spec z).2.2.1⟩
  refine ⟨ε, V₀, Φ₀, hΦ, hz₀V, fun z hz t ht => ⟨?_, ?_⟩⟩
  · exact LocRep.of_flow he₀ hΦ hΦ.isOpen contDiffOn_id (fun _ h => h) hdat ht hz
  · exact (rep_of_flow he₀ hΦ (fun _ h => h) hdat z hz).2 ht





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

/-- The chart reading of a slice of a chart phase flow is the flow itself. -/
private theorem phaseRead_phaseCurve {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₁ ε : ℝ}
    {W : Set (E × E)} {Φ : ℝ × (E × E) → E × E} (hΦ : (S.metric e he).IsC1PhaseFlow t₁ ε W Φ)
    {z : E × E} (hz : z ∈ W) {t : ℝ} (ht : t ∈ Ioo (t₁ - ε) (t₁ + ε)) :
    phaseRead e (phaseCurve e Φ) z t = Φ (t, z) := by
  have hev : (fun s => e (phaseCurve e Φ z s)) =ᶠ[𝓝 t] fun s => (Φ (s, z)).1 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => (phaseCurve_mem hΦ hz hs).2
  refine Prod.ext (phaseCurve_mem hΦ hz ht).2 ?_
  show deriv (fun s => e (phaseCurve e Φ z s)) t = (Φ (t, z)).2
  rw [hev.deriv_eq]
  exact (hasDerivAt_prod_fst (hΦ.ode z hz t ht)).deriv



/-- **The common family on a compact segment.** -/
private theorem __p2m_sourceProof_37e9050962747298 {γ : ℝ → X} {I : Set ℝ} {a b t₀ : ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hab : a ≤ b) (habI : Icc a b ⊆ I) (ht₀ : t₀ ∈ Icc a b) :
    ∃ (L R : ℝ) (V : Set (E × E)), Icc L R ⊆ I ∧
      (∀ t ∈ Ioo L R, ∀ z ∈ V, S.LocRep (chartAt E (γ t₀)) t₀ t z) ∧
      EqOn γ (S.famC (chartAt E (γ t₀)) t₀ (SG22Spec.z0 (E := E) γ t₀)) I ∧

      SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) := by
  set e₀ := chartAt E (γ t₀) with he₀_def
  have he₀ : e₀ ∈ atlas E X := chart_mem_atlas E (γ t₀)
  have hγ₀ : γ t₀ ∈ e₀.source := mem_chart_source E (γ t₀)
  have ht₀I : t₀ ∈ I := habI ht₀
  have hz0 : SG22Spec.z0 (E := E) γ t₀ = (e₀ (γ t₀), deriv (fun t => e₀ (γ t)) t₀) := rfl
  set z₀ := SG22Spec.z0 (E := E) γ t₀ with hz₀_def

  obtain ⟨⟨hID, hEqγ⟩, hloc⟩ := locRep_along (S := S) (t₀ := t₀) he₀ hγ ht₀I hγ₀
  rw [← hz0] at hID hEqγ hloc
  obtain ⟨ε₀, V₀, Φ₀, hΦ₀, hz₀V₀, hbase⟩ :=
    locRep_base (S := S) (t₀ := t₀) he₀ (z₀ := z₀) (e₀.map_source hγ₀)
  -- the closed segment `[L,R] ⊆ I`
  obtain ⟨εa, hεa, hba⟩ := Metric.isOpen_iff.1 hγ.1 a (habI ⟨le_refl a, hab⟩)
  obtain ⟨εb, hεb, hbb⟩ := Metric.isOpen_iff.1 hγ.1 b (habI ⟨hab, le_refl b⟩)
  set L := a - εa / 2 with hL_def
  set R := b + εb / 2 with hR_def
  have hLa : L < a := by linarith
  have hbR : b < R := by linarith
  have hLI : L ∈ I := hba (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hRI : R ∈ I := hbb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hLR : Icc L R ⊆ I := hγ.2.1.Icc_subset hLI hRI
  -- tube lemma on `[L,R] × {z₀}`
  set Wset : Set (ℝ × (E × E)) := {p | S.LocRep e₀ t₀ p.1 p.2} with hWset_def
  have hWo : IsOpen Wset := isOpen_iff_mem_nhds.2 fun p hp =>
    (show S.LocRep e₀ t₀ p.1 p.2 from hp).eventually
  have hsub : Icc L R ×ˢ ({z₀} : Set (E × E)) ⊆ Wset := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact hloc t (hLR ht)
  obtain ⟨u, v, -, hv, hLRu, hz₀v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hWo hsub
  set V := v ∩ V₀ with hV_def
  have hz₀V : z₀ ∈ V := ⟨hz₀v rfl, hz₀V₀⟩
  have hLR' : ∀ t ∈ Ioo L R, ∀ z ∈ V, S.LocRep e₀ t₀ t z := fun t ht z hz =>
    huv (show ((t, z) : ℝ × (E × E)) ∈ u ×ˢ v from ⟨hLRu (Ioo_subset_Icc_self ht), hz.1⟩)

  have ht₀J : t₀ ∈ Ioo L R := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hJI : Ioo L R ⊆ I := Ioo_subset_Icc_self.trans hLR
  have hJdom : ∀ z ∈ V, Ioo L R ⊆ S.domC e₀ t₀ z := fun z hz t ht => (hLR' t ht z hz).mem_dom
  have hgeoJ : ∀ z ∈ V, S.IsSpacetimeGeodesic (S.famC e₀ t₀ z) (Ioo L R) := fun z hz =>
    (famC_spec z).2.2.2.1.congr_mono S isOpen_Ioo isPreconnected_Ioo ⟨t₀, ht₀J⟩ (hJdom z hz)
      fun _ _ => rfl
  have hε₀ := hΦ₀.pos
  have ht₀ε : t₀ ∈ Ioo (t₀ - ε₀) (t₀ + ε₀) := ⟨by linarith, by linarith⟩
  refine ⟨L, R, V, hLR, hLR', hEqγ, hLa, hbR, hJI, hv.inter hΦ₀.isOpen, ?_, hz₀V, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro z hz
    have h := hΦ₀.subset hz.2
    simp only [LorentzMetricC2.phaseDom, mem_prod, S.domain] at h
    exact ⟨h.1, mem_univ _⟩
  · intro z hz
    obtain ⟨-, h2, h3, -, -⟩ := famC_spec (S := S) (e₀ := e₀) (t₀ := t₀) z
    refine ⟨hgeoJ z hz, h2, ?_, by rw [h2]; exact h3⟩
    have hev : S.famC e₀ t₀ z =ᶠ[𝓝 t₀] phaseCurve e₀ Φ₀ z :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀ε) fun t ht => (hbase z hz.2 t ht).2
    rw [phaseRead_congr_nhds e₀ hev, phaseRead_phaseCurve hΦ₀ hz.2 ht₀ε, hΦ₀.init z hz.2]
  · refine ⟨min ε₀ (min (t₀ - L) (R - t₀)), lt_min hε₀ (lt_min (by linarith [ht₀J.1])
      (by linarith [ht₀J.2])), fun t ht => ⟨?_, ?_⟩, fun z hz t ht => ?_⟩
    · linarith [ht.1, min_le_right ε₀ (min (t₀ - L) (R - t₀)), min_le_left (t₀ - L) (R - t₀)]
    · linarith [ht.2, min_le_right ε₀ (min (t₀ - L) (R - t₀)), min_le_right (t₀ - L) (R - t₀)]
    · have htε : t ∈ Ioo (t₀ - ε₀) (t₀ + ε₀) :=
        ⟨by linarith [ht.1, min_le_left ε₀ (min (t₀ - L) (R - t₀))],
          by linarith [ht.2, min_le_left ε₀ (min (t₀ - L) (R - t₀))]⟩
      rw [(hbase z hz.2 t htε).2]
      exact (phaseCurve_mem hΦ₀ hz.2 htε).1
  · intro t ht
    have hev : S.famC e₀ t₀ z₀ =ᶠ[𝓝 t] γ :=
      Filter.mem_of_superset (hγ.1.mem_nhds (hJI ht)) fun s hs => (hEqγ hs).symm
    exact ⟨hev.self_of_nhds, vel_congr_curve hev⟩
  · intro p hp
    exact (hLR' p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  · intro e he p hp hpe
    exact (hLR' p.1 hp.1 p.2 hp.2).read he hpe
  · intro e e' he he' p hp hpe hpe'
    exact phaseRead_transition S (hgeoJ p.2 hp.2) hp.1 he he' hpe hpe'
  · intro e he p hp hpe
    obtain ⟨ε', W', Φ', κ, U', hΦ', hY, hY0, hYd, hκ, hκε, hU', hpU', hwC, hrep⟩ :=
      (hLR' p.1 hp.1 p.2 hp.2).outFlow he hpe
    have hp1 : p.1 ∈ Ioo (p.1 - κ) (p.1 + κ) := ⟨by linarith, by linarith⟩
    have hp1ε : p.1 ∈ Ioo (p.1 - ε') (p.1 + ε') := ⟨by linarith, by linarith⟩
    obtain ⟨hwW, hrepp⟩ := hrep p.2 hpU'
    have hwd : HasFDerivAt (fun z => phaseRead e (S.famC e₀ t₀) z p.1) (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2) p.2 :=
      ((hwC.contDiffAt (hU'.mem_nhds hpU')).differentiableAt (by norm_num)).hasFDerivAt
    -- the `e`-reading as a function of time near `p.1`
    have hevt : (fun τ => phaseRead e (S.famC e₀ t₀) p.2 τ) =ᶠ[𝓝 p.1]
        fun τ => Φ' (τ, phaseRead e (S.famC e₀ t₀) p.2 p.1) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp1) fun τ hτ => (hrepp τ hτ).2.2.1
    -- the initial-value derivative near `p.1`
    have hfd : ∀ τ ∈ Ioo (p.1 - κ) (p.1 + κ),
        fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q τ) p.2 =
          (initDeriv Φ' τ (phaseRead e (S.famC e₀ t₀) p.2 p.1)).comp (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2) := by
      intro τ hτ
      have hτε : τ ∈ Ioo (p.1 - ε') (p.1 + ε') :=
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hev : (fun q => phaseRead e (S.famC e₀ t₀) q τ) =ᶠ[𝓝 p.2]
          fun q => Φ' (τ, phaseRead e (S.famC e₀ t₀) q p.1) :=
        Filter.mem_of_superset (hU'.mem_nhds hpU') fun q hq => ((hrep q hq).2 τ hτ).2.2.1
      rw [hev.fderiv_eq]
      exact ((hY (phaseRead e (S.famC e₀ t₀) p.2 p.1) hwW τ hτε).comp p.2 hwd).fderiv
    refine ⟨?_, hwd, fun h => ?_⟩
    · have hd := hΦ'.ode (phaseRead e (S.famC e₀ t₀) p.2 p.1) hwW p.1 hp1ε
      rw [hΦ'.init _ hwW] at hd
      exact hd.congr_of_eventuallyEq hevt
    · have hd := hYd (phaseRead e (S.famC e₀ t₀) p.2 p.1) hwW p.1 hp1ε (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2 h)
      have hev : (fun τ => fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q τ) p.2 h) =ᶠ[𝓝 p.1]
          fun τ => initDeriv Φ' τ (phaseRead e (S.famC e₀ t₀) p.2 p.1) (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2 h) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp1) fun τ hτ => by
          rw [hfd τ hτ, ContinuousLinearMap.comp_apply]



      have h1 : initDeriv Φ' p.1 (phaseRead e (S.famC e₀ t₀) p.2 p.1) (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2 h) =
          fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q p.1) p.2 h := by
        rw [hY0 _ hwW, ContinuousLinearMap.id_apply]

      rw [h1, hΦ'.init _ hwW] at hd
      exact hd.congr_of_eventuallyEq hev

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_37e9050962747298) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_37e9050962747298
