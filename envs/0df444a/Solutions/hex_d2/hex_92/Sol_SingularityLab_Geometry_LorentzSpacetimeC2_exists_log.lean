-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.exists_log
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:29:40.908719+00:00
-- url     : https://prove2.me/submissions/260ed725-dde1-4e67-9a2a-2934cbcc6167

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
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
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
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_ee.hex_31.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_domainProps_of_tube
import Theorems.hex_d6.hex_17.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exp_tube
import Theorems.hex_74.hex_fc.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_zeroProps_of_tube
import Theorems.hex_4d.hex_19.Thm_SingularityLab_Geometry_prod_fst_equiv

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
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2




end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}













/-- One product ball of data carrying the tube property. -/
private theorem exists_tube_ball {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) :
    ∃ ρ > (0 : ℝ), Metric.ball (e p) ρ ⊆ e.target ∧
      ∀ x ∈ Metric.ball (e p) ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
        S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (exp_tube (S := S) he hp)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 e.open_target (e p) (e.map_source hp)
  refine ⟨min ε ε₂, lt_min hε hε₂, fun y hy => hball₂ (Metric.ball_subset_ball
    (min_le_right ε ε₂) hy), fun x hx v hv => hball ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left ε ε₂))
    (lt_of_lt_of_le (Metric.mem_ball.1 hv) (min_le_left ε ε₂))











end LorentzSpacetimeC2


end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- **§5 core**: one tube radius `ρ`, a radius `r` and the projected IFT log `Φ` with all
`ExpLogProps`. -/
private theorem __p2m_sourceProof_3a88faae0b479c2c {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) :
    ∃ (ρ r : ℝ) (Φ : E → E → E), 0 < ρ ∧ Metric.ball (e p) ρ ⊆ e.target ∧
      (∀ x ∈ Metric.ball (e p) ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
        S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source) ∧
      SG26Spec.ExpLogProps S e (e p) ρ r Φ := by
  obtain ⟨ρ₀, hρ₀, htar₀, hT₀⟩ := exists_tube_ball (S := S) he hp
  set x₀ := e p with hx₀
  have hD₀ := domainProps_of_tube (S := S) he htar₀ hT₀
  have hZ₀ := zeroProps_of_tube (S := S) he htar₀ hT₀ hρ₀
  obtain ⟨Lsh, hLsh, hLshs⟩ := hZ₀.2
  have hB₀o : IsOpen (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hz₀ : ((x₀, 0) : E × E) ∈ Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀ :=
    ⟨Metric.mem_ball_self hρ₀, Metric.mem_ball_self hρ₀⟩
  have hRC : ContDiffOn ℝ 1 (fun z : E × E => S.expRead e z.1 z.2)
      (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) := hD₀.2.2.2.2
  have hFC : ContDiffOn ℝ 1 (S.endPair e) (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) :=
    contDiffOn_fst.prodMk hRC
  have hJd : ∀ z ∈ Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀,
      HasFDerivAt (fun z : E × E => S.expRead e z.1 z.2)
        (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) z) z := fun z hz =>
    ((hRC.contDiffAt (hB₀o.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hF' : HasFDerivAt (S.endPair e) (Lsh : E × E →L[ℝ] E × E) (x₀, 0) := by
    rw [hLsh]
    exact (hZ₀.1 x₀ (Metric.mem_ball_self hρ₀)).2.2.2.2
  have hstrict : HasStrictFDerivAt (S.endPair e) (Lsh : E × E →L[ℝ] E × E) (x₀, 0) :=
    (hFC.contDiffAt (hB₀o.mem_nhds hz₀)).hasStrictFDerivAt' hF' one_ne_zero
  set P := hstrict.toOpenPartialHomeomorph (S.endPair e) with hP
  have hPF : (P : E × E → E × E) = S.endPair e := hstrict.toOpenPartialHomeomorph_coe
  have hz₀P : ((x₀, 0) : E × E) ∈ P.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- the actual fibre derivative
  have hDc : ContinuousOn (fun z : E × E =>
      (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ E E))
      (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) :=
    ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).continuous.comp_continuousOn
      (hRC.continuousOn_fderiv_of_isOpen hB₀o le_rfl)
  have hDz₀ : (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) (x₀, 0)).comp
      (ContinuousLinearMap.inr ℝ E E) = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    rw [(hZ₀.1 x₀ (Metric.mem_ball_self hρ₀)).2.2.1.fderiv]
    refine ContinuousLinearMap.ext fun w => ?_
    simp
  set N₁ : Set (E × E) := P.source ∩ ((Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) ∩
    (fun z : E × E => (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) z).comp
      (ContinuousLinearMap.inr ℝ E E)) ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) with hN₁
  have hN₁o : IsOpen N₁ :=
    P.open_source.inter (hDc.isOpen_inter_preimage hB₀o ContinuousLinearEquiv.isOpen)
  have hz₀N₁ : ((x₀, 0) : E × E) ∈ N₁ := ⟨hz₀P, hz₀, ContinuousLinearEquiv.refl ℝ E, hDz₀.symm⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hN₁o _ hz₀N₁
  set ρ := min ε ρ₀ with hρ_def
  have hρ : 0 < ρ := lt_min hε hρ₀
  have hρρ₀ : ρ ≤ ρ₀ := min_le_right _ _
  have hprod : ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ((x, v) : E × E) ∈ N₁ := by
    intro x hx v hv
    apply hεN
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.1 hv) (min_le_left _ _))
  have hfib : ∀ x ∈ Metric.ball x₀ ρ₀, ∀ v ∈ Metric.ball (0 : E) ρ₀,
      HasFDerivAt (S.expRead e x) ((fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) (x, v)).comp
        (ContinuousLinearMap.inr ℝ E E)) v := by
    intro x hx v hv
    have hin : HasFDerivAt (fun w : E => ((x, w) : E × E)) (ContinuousLinearMap.inr ℝ E E) v :=
      (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
    exact HasFDerivAt.comp (g := fun z : E × E => S.expRead e z.1 z.2) v (hJd (x, v) ⟨hx, hv⟩) hin
  -- the target neighbourhood
  have hx₀b : x₀ ∈ Metric.ball x₀ ρ₀ := Metric.mem_ball_self hρ₀
  have hFz₀ : S.endPair e (x₀, 0) = (x₀, x₀) := by
    show ((x₀, S.expRead e x₀ 0) : E × E) = (x₀, x₀)
    rw [(hZ₀.1 x₀ hx₀b).2.1]
  have hPs₀ : P.symm (x₀, x₀) = (x₀, 0) := by
    rw [← hFz₀, ← hPF]
    exact P.left_inv hz₀P
  have hN₂o : IsOpen (P.target ∩ P.symm ⁻¹' (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)) :=
    P.isOpen_inter_preimage_symm (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hx₀N₂ : ((x₀, x₀) : E × E) ∈ P.target ∩ P.symm ⁻¹' (Metric.ball x₀ ρ ×ˢ
      Metric.ball (0 : E) ρ) := by
    refine ⟨?_, ?_⟩
    · rw [← hFz₀, ← hPF]
      exact P.map_source hz₀P
    · rw [mem_preimage, hPs₀]
      exact ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
  obtain ⟨ε₂, hε₂, hε₂N⟩ := Metric.isOpen_iff.1 hN₂o _ hx₀N₂
  set r := min ε₂ ρ with hr_def
  have hr : 0 < r := lt_min hε₂ hρ
  have hrρ : r ≤ ρ := min_le_right _ _
  have htarg : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ((x, y) : E × E) ∈ P.target ∩ P.symm ⁻¹' (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ) := by
    intro x hx y hy
    apply hε₂N
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_left _ _))
  have hsymm : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      P.symm (x, y) = (x, (P.symm (x, y)).2) ∧ S.expRead e x (P.symm (x, y)).2 = y ∧
        (P.symm (x, y)).2 ∈ Metric.ball (0 : E) ρ := by
    intro x hx y hy
    obtain ⟨hT, hB⟩ := htarg x hx y hy
    have hR := P.right_inv hT
    rw [hPF] at hR
    have h1 : (P.symm (x, y)).1 = x := congrArg Prod.fst hR
    have h2 : S.expRead e (P.symm (x, y)).1 (P.symm (x, y)).2 = y := congrArg Prod.snd hR
    rw [h1] at h2
    exact ⟨Prod.ext h1 rfl, h2, hB.2⟩
  have hball : ∀ {x : E}, x ∈ Metric.ball x₀ ρ → x ∈ Metric.ball x₀ ρ₀ :=
    fun hx => Metric.ball_subset_ball hρρ₀ hx
  have hball0 : ∀ {v : E}, v ∈ Metric.ball (0 : E) ρ → v ∈ Metric.ball (0 : E) ρ₀ :=
    fun hv => Metric.ball_subset_ball hρρ₀ hv
  have hballr : ∀ {x : E}, x ∈ Metric.ball x₀ r → x ∈ Metric.ball x₀ ρ :=
    fun hx => Metric.ball_subset_ball hrρ hx
  refine ⟨ρ, r, fun x y => (P.symm (x, y)).2, hρ, fun y hy => htar₀ (hball hy),
    fun x hx v hv t ht => hT₀ x (hball hx) v (hball0 hv) t ht, hr, hrρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- fibre injectivity and actual invertible fibre derivative
    intro x hx
    refine ⟨fun v hv v' hv' heq => ?_, fun v hv => ?_⟩
    · have hPeq : P (x, v) = P (x, v') := by
        rw [hPF]
        show ((x, S.expRead e x v) : E × E) = (x, S.expRead e x v')
        rw [heq]
      exact congrArg Prod.snd (P.injOn (hprod x hx v hv).1 (hprod x hx v' hv').1 hPeq)
    · have hd := hfib x (hball hx) v (hball0 hv)
      refine ⟨by rw [hd.fderiv]; exact hd, ?_⟩
      obtain ⟨L, hL⟩ := (hprod x hx v hv).2.2
      exact ⟨L, hL.trans hd.fderiv.symm⟩
  · -- the log reads back the actual endpoint
    intro x hx y hy
    obtain ⟨-, h2, h3⟩ := hsymm x hx y hy
    refine ⟨h3, h2, ?_⟩
    have hsrc : S.expPoint e x (P.symm (x, y)).2 ∈ e.source :=
      (hT₀ x (hball (hballr hx)) _ (hball0 h3) 1 ⟨by norm_num, by norm_num⟩).2
    calc S.expPoint e x (P.symm (x, y)).2
        = e.symm (e (S.expPoint e x (P.symm (x, y)).2)) := (e.left_inv hsrc).symm
      _ = e.symm y := by
        show e.symm (S.expRead e x (P.symm (x, y)).2) = e.symm y
        rw [h2]
  · -- joint `C¹`
    intro w hw
    obtain ⟨hT, hB⟩ := htarg w.1 hw.1 w.2 hw.2
    have ha : P.symm w ∈ Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀ :=
      ⟨hball hB.1, hball0 hB.2⟩
    obtain ⟨L, hL⟩ := (hprod (P.symm w).1 hB.1 (P.symm w).2 hB.2).2.2
    obtain ⟨M, hM⟩ := prod_fst_equiv _ L hL
    have hFd : HasFDerivAt P (M : E × E →L[ℝ] E × E) (P.symm w) := by
      rw [hPF, hM]
      exact hasFDerivAt_fst.prodMk (hJd (P.symm w) ha)
    have hFc : ContDiffAt ℝ 1 P (P.symm w) := by
      rw [hPF]
      exact hFC.contDiffAt (hB₀o.mem_nhds ha)
    exact (contDiffAt_snd.comp w (P.contDiffAt_symm hT hFd hFc)).contDiffWithinAt
  · -- `Φ x x = 0`
    intro x hx
    have hsrc : ((x, 0) : E × E) ∈ P.source :=
      (hprod x (hballr hx) 0 (Metric.mem_ball_self hρ)).1
    have hF : P (x, 0) = (x, x) := by
      rw [hPF]
      show ((x, S.expRead e x 0) : E × E) = (x, x)
      rw [(hZ₀.1 x (hball (hballr hx))).2.1]
    show (P.symm (x, x)).2 = 0
    rw [← hF, P.left_inv hsrc]
  · -- explicit local uniqueness range
    intro x hx v hv hrv
    have hsrc : ((x, v) : E × E) ∈ P.source := (hprod x (hballr hx) v hv).1
    have hF : P (x, v) = (x, S.expRead e x v) := by rw [hPF]; rfl
    show (P.symm (x, S.expRead e x v)).2 = v
    rw [← hF, P.left_inv hsrc]
  · -- diagonal derivatives
    intro x hx
    have hT := (htarg x hx x hx).1
    have hsrc : ((x, 0) : E × E) ∈ P.source :=
      (hprod x (hballr hx) 0 (Metric.mem_ball_self hρ)).1
    have hF : P (x, 0) = (x, x) := by
      rw [hPF]
      show ((x, S.expRead e x 0) : E × E) = (x, x)
      rw [(hZ₀.1 x (hball (hballr hx))).2.1]
    have hPx : P.symm (x, x) = (x, 0) := by rw [← hF, P.left_inv hsrc]
    have hFd : HasFDerivAt P (Lsh : E × E →L[ℝ] E × E) (P.symm (x, x)) := by
      rw [hPx, hPF, hLsh]
      exact (hZ₀.1 x (hball (hballr hx))).2.2.2.2
    have hsd := (P.hasFDerivAt_symm hT hFd).snd
    have hΦd : HasFDerivAt (fun w : E × E => (P.symm (w.1, w.2)).2)
        (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x, x) := by
      refine hsd.congr_fderiv (ContinuousLinearMap.ext fun w : E × E => ?_)
      show (Lsh.symm w).2 = w.2 - w.1
      rw [hLshs]
    refine ⟨hΦd, ?_⟩
    have hin : HasFDerivAt (fun y : E => ((x, y) : E × E)) (ContinuousLinearMap.inr ℝ E E) x :=
      (hasFDerivAt_const x x).prodMk (hasFDerivAt_id x)
    have hc := HasFDerivAt.comp (g := fun w : E × E => (P.symm (w.1, w.2)).2) x hΦd hin
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun w : E => ?_)
    simp



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_3a88faae0b479c2c) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_3a88faae0b479c2c
