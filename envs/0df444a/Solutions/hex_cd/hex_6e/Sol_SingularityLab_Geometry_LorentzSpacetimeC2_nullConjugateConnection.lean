-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:44:25.343613+00:00
-- url     : https://prove2.me/submissions/9669c093-c423-4774-8a11-a6484b5f939c

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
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
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_97.hex_9b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_parallel_vel
import Theorems.hex_72.hex_e5.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_parallelAlong
import Theorems.hex_c4.hex_35.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_nullConjugateScreen
import Theorems.hex_af.hex_99.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_nullCorrectionBridge
import Theorems.hex_9f.hex_01.Thm_SingularityLab_Geometry_nullBrokenIndex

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
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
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
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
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
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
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



variable {M}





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

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

























private theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]



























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



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)







/-- The pairing along `γ` near `t`, written in one fixed chart. -/
private theorem gA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W =ᶠ[𝓝 t] fun s => (S.metric e he).g (e (γ s)) (rep e γ V s) (rep e γ W s) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  exact S.gA_chart he hs





/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
private theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s))
    (S.metric_mem_U hc htc) hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'































































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem gA_comm (σ : ℝ → X) (A B : ℝ → E) (s : ℝ) : S.gA σ A B s = S.gA σ B A s :=
  (S.met (σ s)).symm (S.met_mem_U (σ s)) (A s) (B s)

variable (S)







end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}









end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_fsmul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (f : ℝ → ℝ) (V : ℝ → E) :
    rep e γ (fun t => f t • V t) = fun t => f t • rep e γ V t :=
  funext fun s => by simp only [rep, map_smul]

private theorem rep_add_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (ε : ℝ) :
    rep e γ (fun t => V t + ε • W t) = fun t => rep e γ V t + ε • rep e γ W t :=
  funext fun s => by simp only [rep, map_add, map_smul]

private theorem c1Along_fsmul {γ : ℝ → X} {I : Set ℝ} {f : ℝ → ℝ} {V : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hV : C1Along γ V I) : C1Along γ (fun t => f t • V t) I := fun t ht => by
  rw [rep_fsmul]
  exact hf.contDiffAt.smul (hV t ht)

private theorem c1Along_add_smul {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : C1Along γ V I)
    (hW : C1Along γ W I) (ε : ℝ) : C1Along γ (fun t => V t + ε • W t) I := fun t ht => by
  rw [rep_add_smul]
  exact (hV t ht).add ((hW t ht).const_smul ε)

private theorem c1Along_smul {γ : ℝ → X} {I : Set ℝ} {W : ℝ → E} (hW : C1Along γ W I) (ε : ℝ) :
    C1Along γ (fun t => ε • W t) I := c1Along_fsmul contDiff_const hW





namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}



















end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_zero_field (e : OpenPartialHomeomorph X E) (γ : ℝ → X) :
    rep e γ (fun _ => (0 : E)) = fun _ => 0 :=
  funext fun s => by simp only [rep, map_zero]

private theorem c1Along_zero_field {γ : ℝ → X} {I : Set ℝ} : C1Along γ (fun _ => (0 : E)) I :=
  fun t _ => by rw [rep_zero_field]; exact contDiffAt_const

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

private theorem covDA_zero_field {t : ℝ} : S.covDA γ (fun _ => (0 : E)) t = 0 := by
  simp only [covDA, LorentzMetricC2.covD, rep_zero_field, deriv_const, map_zero, add_zero]

private theorem indexDensity_zero_field {t : ℝ} : S.indexDensity γ (fun _ => (0 : E)) t = 0 := by
  have hR : S.riemA γ (fun _ => (0 : E)) (vel γ) (vel γ) t = 0 := by
    show (S.met (γ t)).riemOp _ _ _ 0 = 0
    exact map_zero _
  simp only [indexDensity, gA, S.covDA_zero_field, hR, map_zero, sub_zero]

private theorem indexForm_zero_field (a b : ℝ) : S.indexForm γ (fun _ => (0 : E)) a b = 0 := by
  show (∫ t in a..b, S.indexDensity γ (fun _ => (0 : E)) t) = 0
  simp only [S.indexDensity_zero_field, intervalIntegral.integral_zero]







end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Prim

variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}

















private theorem gA_vel_parallel_eq (hγ : S.IsSpacetimeGeodesic γ I) {L : ℝ → E}
    (hL : S.IsParallelAlong γ L I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    S.gA γ (vel γ) L t = S.gA γ (vel γ) L t₀ := by
  have hv := hγ.parallel_vel S
  have hdh : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) L) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hL u hu).1
    rwa [show S.gA γ (S.covDA γ (vel γ)) L u = 0 by simp [gA, (hv u hu).2],
      show S.gA γ (vel γ) (S.covDA γ L) u = 0 by simp [gA, (hL u hu).2], add_zero] at this
  obtain ⟨c, hc⟩ := hγ.1.exists_is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdh u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdh u hu).deriv)
  rw [hc t ht, hc t₀ ht₀]

end Prim

section Piece

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E}



end Piece





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- **§5 general null main root** (`NullConjugateConnection`). -/
private theorem __p2m_sourceProof_f48d3e55a7fe4b24 : SG25Spec.NullConjugateConnection (E := E) (X := X) := by
  intro S γ I a b t₀ t₁ hγ habI hat₀ ht₁b hconj hv0 hnull0 hfut
  obtain ⟨-, ht₀I, ht₁I, h01, J, hJ, hJ0, hP0, hJ1⟩ := hconj
  have hab : a < b := by linarith
  have hbI : b ∈ I := habI ⟨hab.le, le_rfl⟩
  obtain ⟨hNI, -, -, -, -⟩ :=
    nullConjugateScreen S γ I t₀ t₁ J hγ ht₀I ht₁I h01 hJ hJ0 hP0 hJ1 hv0 hnull0
  obtain ⟨P, hP, hPt⟩ := S.exists_parallelAlong hγ ht₁I (-S.covDA γ J t₁)
  obtain ⟨-, -, hJC, -, hWC, horthJW, hW0, hWb, -, -, -, hquad⟩ :=
    nullBrokenIndex S γ I t₀ t₁ b J P hγ ht₀I hbI h01 ht₁b hJ hJ0 hP0 hJ1 hv0 hnull0 hP hPt
  set W := conjCorrector P t₀ t₁ b with hW_def
  set ε := conjEps (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
    (S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b) with hε_def
  obtain ⟨hsum, hneg⟩ := hquad ε
  have hIneg : S.indexForm γ (fun _ => (0 : E)) a t₀ +
      S.indexForm γ (fun t => J t + ε • W t) t₀ t₁ + S.indexForm γ (fun t => ε • W t) t₁ b < 0 := by
    rw [S.indexForm_zero_field, zero_add, hsum]; exact hneg rfl
  have hV1C : C1Along γ (fun t => J t + ε • W t) I := c1Along_add_smul hJC hWC ε
  have hV2C : C1Along γ (fun t => ε • W t) I := c1Along_smul hWC ε
  have ho1 : ∀ t ∈ I, S.gA γ (fun t => J t + ε • W t) (vel γ) t = 0 := fun t ht => by
    have h1 := (horthJW t ht).1
    have h2 := (horthJW t ht).2
    simp only [gA] at h1 h2 ⊢
    rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1, h2]
    ring
  have ho2 : ∀ t ∈ I, S.gA γ (fun t => ε • W t) (vel γ) t = 0 := fun t ht => by
    have h2 := (horthJW t ht).2
    simp only [gA] at h2 ⊢
    rw [map_smul, _root_.smul_apply, smul_eq_mul, h2, mul_zero]
  have ho0 : ∀ t ∈ I, S.gA γ (fun _ => (0 : E)) (vel γ) t = 0 := fun t _ => by
    simp [gA]
  have hV1t₀ : J t₀ + ε • W t₀ = 0 := by rw [hJ0, hW0, smul_zero, add_zero]
  have hV12 : J t₁ + ε • W t₁ = ε • W t₁ := by rw [hJ1, zero_add]
  have hV2b : ε • W b = 0 := by rw [hWb, smul_zero]
  -- the internal parallel `L` from the normalized time field at `γ t₀`
  have ht₀ab : t₀ ∈ Icc a b := ⟨hat₀, by linarith⟩
  have hx : S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀ < 0 := by
    rw [S.gA_comm]; exact hfut t₀ ht₀ab
  obtain ⟨L, hL, hLt₀⟩ := S.exists_parallelAlong hγ ht₀I
    ((-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀)⁻¹) • S.timeVecC2 (γ t₀))
  have hLg0 : S.gA γ (vel γ) L t₀ = -1 := by
    have hne0 : S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀ ≠ 0 := hx.ne
    have hlin : S.gA γ (vel γ) L t₀ = (-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀)⁻¹) *
        S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀ := by
      show (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (L t₀) = _
      rw [hLt₀, map_smul, smul_eq_mul]
      rfl
    rw [hlin, neg_mul, inv_mul_cancel₀ hne0]
  have hLg : ∀ t ∈ I, S.gA γ (vel γ) L t = -1 := fun t ht => by
    rw [S.gA_vel_parallel_eq hγ hL ht₀I ht, hLg0]
  have hbridge := nullCorrectionBridge S γ I (fun _ => (0 : E)) (fun t => J t + ε • W t)
    (fun t => ε • W t) L a t₀ t₁ b hγ hab habI hat₀ h01.le ht₁b.le
    (fun t ht => (hNI t (habI ht)).1) (fun t ht => (hNI t (habI ht)).2) hfut
    c1Along_zero_field hV1C hV2C ho0 ho1 ho2 rfl hV1t₀.symm hV12 hV2b hIneg hL hLg
  exact ⟨fun _ => (0 : E), fun t => J t + ε • W t, fun t => ε • W t, L, fun _ => rfl, hV1C, hV2C,
    fun t ht => ⟨ho1 t ht, ho2 t ht⟩, hV1t₀, hV12, hV2b, hIneg, hL, hLt₀, hLg, hbridge⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f48d3e55a7fe4b24) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f48d3e55a7fe4b24
