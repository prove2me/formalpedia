-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:23:56.9206+00:00
-- url     : https://prove2.me/submissions/9caba3c0-c616-4aea-a14d-b0d2122f99bb

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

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
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- **Product rule along a curve** (metric compatibility). -/
private theorem hasDerivAt_g_along {γ V W : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s))
      (M.g (γ t) (M.covD γ V t) (W t) + M.g (γ t) (V t) (M.covD γ W t)) t := by
  have hg : HasDerivAt (fun s => M.g (γ s)) (fderiv ℝ M.g (γ t) (deriv γ t)) t :=
    (M.differentiableAt_g hγU).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h := (hg.clm_apply hV.hasDerivAt).clm_apply hW.hasDerivAt
  refine h.congr_deriv ?_
  simp only [covD, map_add, _root_.add_apply]
  rw [M.compat hγU]
  ring

/-- `g(V,W)` is constant on a preconnected open set along which `V`, `W` are parallel. -/
private theorem g_const_of_covD_zero {γ V W : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hγU : ∀ t ∈ I, γ t ∈ M.U) (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hV : ∀ t ∈ I, DifferentiableAt ℝ V t) (hW : ∀ t ∈ I, DifferentiableAt ℝ W t)
    (hDV : ∀ t ∈ I, M.covD γ V t = 0) (hDW : ∀ t ∈ I, M.covD γ W t = 0) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    M.g (γ s) (V s) (W s) = M.g (γ t) (V t) (W t) := by
  have hd : ∀ u ∈ I, HasDerivAt (fun s => M.g (γ s) (V s) (W s)) 0 u := by
    intro u hu
    have := M.hasDerivAt_g_along (hγU u hu) (hγ u hu) (hV u hu) (hW u hu)
    rwa [hDV u hu, hDW u hu, map_zero, _root_.zero_apply, map_zero, zero_add]
      at this
  exact hI.is_const_of_deriv_eq_zero hIc
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) hs ht

variable {M}

/-- The geodesic equation is `covD γ γ' = 0`. -/
private theorem IsGeodesic.covD_velocity {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) : M.covD γ (deriv γ) t = 0 := by
  simp [covD, (h.hasDerivAt_deriv t ht).deriv]

/-- **Conservation of `g(γ',γ')`** along a geodesic of the `C²` metric. -/
private theorem IsGeodesic.g_velocity_const {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    M.g (γ s) (deriv γ s) (deriv γ s) = M.g (γ t) (deriv γ t) (deriv γ t) :=
  M.g_const_of_covD_zero h.isOpen h.isPreconnected h.mem_U
    (fun u hu => (h.hasDerivAt u hu).differentiableAt)
    (fun u hu => (h.hasDerivAt_deriv u hu).differentiableAt)
    (fun u hu => (h.hasDerivAt_deriv u hu).differentiableAt)
    (fun _ hu => h.covD_velocity hu) (fun _ hu => h.covD_velocity hu) hs ht

variable (M)







variable {M}







variable (M)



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

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)





















































/-- **Conservation of the metric velocity norm** on the whole connected parameter set of a
space-time geodesic (chartwise SG-17 conservation + open–closed propagation). -/
private theorem IsSpacetimeGeodesic.__p2m_sourceProof_1d18fc1e194d36cf {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    S.gA γ (vel γ) (vel γ) s = S.gA γ (vel γ) (vel γ) t := by
  -- locally constant near every parameter
  have hloc : ∀ r ∈ I, ∀ᶠ q in 𝓝 r, S.gA γ (vel γ) (vel γ) q = S.gA γ (vel γ) (vel γ) r := by
    intro r hr
    set c := chartAt E (γ r)
    have hc : c ∈ atlas E X := chart_mem_atlas E (γ r)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart h.1 hr (h.continuousAt S hr)
      (mem_chart_source E (γ r))
    have hg := h.chart_Ioo S hc hε hsub hse
    have hrL : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hrL] with q hq
    rw [S.gA_vel_chart (h.curveDiffAt S (hsub hq)) hc (hse q hq),
      S.gA_vel_chart (h.curveDiffAt S hr) hc (hse r hrL)]
    exact hg.g_velocity_const hq hrL
  set A : Set ℝ := {q | S.gA γ (vel γ) (vel γ) q = S.gA γ (vel γ) (vel γ) t}
  have key : I ⊆ A := by
    refine subset_of_open_closed h.2.1 ?_ ?_ ht rfl
    · intro r hr hrA
      filter_upwards [hloc r hr] with q hq
      exact hq.trans hrA
    · intro r hr hfreq
      obtain ⟨q, hq, hqA⟩ := ((hfreq.and_eventually (hloc r hr)).exists)
      exact hqA.symm.trans hq
  exact key hs

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.__p2m_sourceProof_1d18fc1e194d36cf) := @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.__p2m_sourceProof_1d18fc1e194d36cf
