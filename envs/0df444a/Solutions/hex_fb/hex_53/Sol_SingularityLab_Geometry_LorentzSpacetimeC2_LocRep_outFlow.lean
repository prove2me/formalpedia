-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:39:21.847854+00:00
-- url     : https://prove2.me/submissions/9ef608d4-8d06-43d7-b289-4ecb7ce677ce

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
import Theorems.hex_f3.hex_4f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_read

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

variable {M : LorentzMetricC2 E}



/-- The phase `(c, c′)` of a chart geodesic solves the actual spray. -/
private theorem IsGeodesic.hasDerivAt_phase {c : ℝ → E} {K : Set ℝ} (h : M.IsGeodesic c K) {t : ℝ}
    (ht : t ∈ K) : HasDerivAt (fun τ => (c τ, deriv c τ)) (M.geodesicField (c t, deriv c t)) t :=
  (h.hasDerivAt t ht).prodMk (h.hasDerivAt_deriv t ht)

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

private theorem contDiffAt_comp_of_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : ContDiffAt ℝ 1 g y) (hf : ContDiffAt ℝ 1 f x) (hy : f x = y) :
    ContDiffAt ℝ 1 (g ∘ f) x := by
  subst hy
  exact hg.comp x hf

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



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



private theorem LocRep.mem_dom {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    t₁ ∈ S.domC e₀ t₀ z₁ := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact (hrep z₁ hz₁).1 ht₁





/-- The time slice of the family is continuous on the `z`-set of a `LocRep` box. -/
private theorem LocRep.continuousAt_slice {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ContinuousAt (fun z => S.famC e₀ t₀ z t₁) z₁ :=
  h.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

/-- The time slice of an output-chart reading is `C¹` at a `LocRep` point. -/
private theorem LocRep.read_slice {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hs : S.famC e₀ t₀ z₁ t₁ ∈ e'.source) :
    ContDiffAt ℝ 1 (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) z₁ :=
  contDiffAt_comp_of_eq (h.read he' hs) (contDiffAt_const.prodMk contDiffAt_id) rfl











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



/-- **Output-chart representation** of the family by a fresh SG-21 flow of that chart. -/
private theorem LocRep.__p2m_sourceProof_a25f5649aa700db7 {t₁ : ℝ} {z₁ : E × E} (hL : S.LocRep e₀ t₀ t₁ z₁)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hs : S.famC e₀ t₀ z₁ t₁ ∈ e'.source) :
    ∃ (ε' : ℝ) (W' : Set (E × E)) (Φ' : ℝ × (E × E) → E × E) (κ : ℝ) (U' : Set (E × E)),
      (S.metric e' he').IsC1PhaseFlow t₁ ε' W' Φ' ∧
      (∀ z ∈ W', ∀ t ∈ Ioo (t₁ - ε') (t₁ + ε'),
        HasFDerivAt (fun q => Φ' (t, q)) (initDeriv Φ' t z) z) ∧
      (∀ z ∈ W', initDeriv Φ' t₁ z = ContinuousLinearMap.id ℝ (E × E)) ∧
      (∀ z ∈ W', ∀ t ∈ Ioo (t₁ - ε') (t₁ + ε'), ∀ h : E × E,
        HasDerivAt (fun τ => initDeriv Φ' τ z h)
          (fderiv ℝ (S.metric e' he').geodesicField (Φ' (t, z)) (initDeriv Φ' t z h)) t) ∧
      0 < κ ∧ κ ≤ ε' ∧ IsOpen U' ∧ z₁ ∈ U' ∧
      ContDiffOn ℝ 1 (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) U' ∧
      ∀ z ∈ U', phaseRead e' (S.famC e₀ t₀) z t₁ ∈ W' ∧ ∀ t ∈ Ioo (t₁ - κ) (t₁ + κ),
        S.LocRep e₀ t₀ t z ∧ S.famC e₀ t₀ z t ∈ e'.source ∧
        phaseRead e' (S.famC e₀ t₀) z t = Φ' (t, phaseRead e' (S.famC e₀ t₀) z t₁) ∧
        S.famC e₀ t₀ z t = phaseCurve e' Φ' (phaseRead e' (S.famC e₀ t₀) z t₁) t := by
  obtain ⟨a, b, U, hab, hU, hz₁U, hall⟩ := hL.box
  have hζ₁ : phaseRead e' (S.famC e₀ t₀) z₁ t₁ ∈ (S.metric e' he').phaseDom :=
    ⟨by rw [S.domain]; exact e'.map_source hs, mem_univ _⟩
  obtain ⟨ε', W', Φ', hΦ', hζW', huniq, -, hY, -, hY0, hYd, -⟩ :=
    (S.metric e' he').exists_localPhaseFlow t₁ hζ₁
  have hN : (fun q : ℝ × (E × E) => S.famC e₀ t₀ q.2 q.1) ⁻¹' e'.source ∈
      𝓝 ((t₁, z₁) : ℝ × (E × E)) :=
    hL.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hs)
  have hB : Ioo a b ×ˢ U ∈ 𝓝 ((t₁, z₁) : ℝ × (E × E)) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds hab) (hU.mem_nhds hz₁U)
  obtain ⟨u, v, hu, ht₁u, hv, hz₁v, huv⟩ := mem_nhds_prod_iff'.1 (Filter.inter_mem hN hB)
  obtain ⟨κ₀, hκ₀, hball⟩ := Metric.isOpen_iff.1 hu t₁ ht₁u
  set κ := min κ₀ ε' with hκ_def
  have hκ : 0 < κ := lt_min hκ₀ hΦ'.pos
  have hfc : ContinuousOn (fun z => S.famC e₀ t₀ z t₁) (U ∩ v) := fun z hz =>
    (hall t₁ hab z hz.1).continuousAt_slice.continuousWithinAt
  set U₂ := (U ∩ v) ∩ (fun z => S.famC e₀ t₀ z t₁) ⁻¹' e'.source with hU₂_def
  have hU₂ : IsOpen U₂ := hfc.isOpen_inter_preimage (hU.inter hv) e'.open_source
  have hwC : ContDiffOn ℝ 1 (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) U₂ := fun z hz =>
    ((hall t₁ hab z hz.1.1).read_slice he' hz.2).contDiffWithinAt
  set U' := U₂ ∩ (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) ⁻¹' W' with hU'_def
  have hU' : IsOpen U' := hwC.continuousOn.isOpen_inter_preimage hU₂ hΦ'.isOpen
  have hz₁U' : z₁ ∈ U' := ⟨⟨⟨hz₁U, hz₁v⟩, hs⟩, hζW'⟩
  refine ⟨ε', W', Φ', κ, U', hΦ', hY, hY0, hYd, hκ, min_le_right _ _, hU', hz₁U',
    hwC.mono inter_subset_left, fun z hz => ⟨hz.2, ?_⟩⟩
  have hK : ∀ τ ∈ Ioo (t₁ - κ) (t₁ + κ), S.LocRep e₀ t₀ τ z ∧ S.famC e₀ t₀ z τ ∈ e'.source := by
    intro τ hτ
    have hτu : τ ∈ u := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2, min_le_left κ₀ ε'])
    have hmem := huv (show ((τ, z) : ℝ × (E × E)) ∈ u ×ˢ v from ⟨hτu, hz.1.1.2⟩)

    exact ⟨hall τ hmem.2.1 z hmem.2.2, hmem.1⟩
  have hKt₁ : t₁ ∈ Ioo (t₁ - κ) (t₁ + κ) := ⟨by linarith, by linarith⟩
  have hKdom : Ioo (t₁ - κ) (t₁ + κ) ⊆ S.domC e₀ t₀ z := fun τ hτ => (hK τ hτ).1.mem_dom
  have hgeo : (S.metric e' he').IsGeodesic (fun s => e' (S.famC e₀ t₀ z s))
      (Ioo (t₁ - κ) (t₁ + κ)) :=
    (famC_spec z).2.2.2.1.chart S he' isOpen_Ioo isPreconnected_Ioo ⟨t₁, hKt₁⟩ hKdom
      fun τ hτ => (hK τ hτ).2
  have hEq := huniq _ hz.2 (fun τ => phaseRead e' (S.famC e₀ t₀) z τ) (Ioo (t₁ - κ) (t₁ + κ))
    isOpen_Ioo isPreconnected_Ioo hKt₁ rfl fun τ hτ => hgeo.hasDerivAt_phase hτ
  intro t ht
  have htε : t ∈ Ioo (t₁ - ε') (t₁ + ε') :=
    ⟨by linarith [ht.1, min_le_right κ₀ ε'], by linarith [ht.2, min_le_right κ₀ ε']⟩
  have hval : phaseRead e' (S.famC e₀ t₀) z t = Φ' (t, phaseRead e' (S.famC e₀ t₀) z t₁) :=
    hEq ⟨ht, htε⟩
  refine ⟨(hK t ht).1, (hK t ht).2, hval, ?_⟩
  show S.famC e₀ t₀ z t = e'.symm (Φ' (t, phaseRead e' (S.famC e₀ t₀) z t₁)).1
  rw [← hval]
  exact (e'.left_inv (hK t ht).2).symm



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.__p2m_sourceProof_a25f5649aa700db7) := @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.__p2m_sourceProof_a25f5649aa700db7
