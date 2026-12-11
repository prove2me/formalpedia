-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.c2PointConeAngularJ_jacobi
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:20:59.622074+00:00
-- url     : https://prove2.me/submissions/0c66a367-7443-4791-a487-0c02ff2d8bdd

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_e0.hex_4a.Def_SingularityLab_C2Context_Geometry_C2PointConeVariation
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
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
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.hex_66.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_49.hex_19.Thm_SingularityLab_Analysis_exists_c1_flow
import Theorems.hex_f8.hex_0b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_variation
import Theorems.hex_41.hex_cd.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_locRep_along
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
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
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





private theorem fderiv_eq_id_of_eqOn {V : Set (E × E)} (hV : IsOpen V) {f : E × E → E × E}
    (hf : ∀ z ∈ V, f z = z) {z₀ : E × E} (hz₀ : z₀ ∈ V) :
    fderiv ℝ f z₀ = ContinuousLinearMap.id ℝ (E × E) := by
  have hev : f =ᶠ[𝓝 z₀] id := Filter.mem_of_superset (hV.mem_nhds hz₀) fun z hz => hf z hz
  rw [hev.fderiv_eq, fderiv_id]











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

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}







/-- The actual `e`-phase of the family at time `0` is the datum. -/
private theorem phaseRead_famC_init {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {z : E × E}
    (hz : z.1 ∈ e.target) : phaseRead e (S.famC e 0) z 0 = z := by
  obtain ⟨ε, V₀, Φ₀, hΦ, hzV, hbase⟩ := locRep_base (S := S) (t₀ := 0) he (z₀ := z) hz
  have hε := hΦ.pos
  have ht₀ : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hev : S.famC e 0 z =ᶠ[𝓝 0] phaseCurve e Φ₀ z :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) fun t ht => (hbase z hzV t ht).2
  rw [phaseRead_congr_nhds e hev, phaseRead_phaseCurve hΦ hzV ht₀, hΦ.init z hzV]

















end LorentzSpacetimeC2


end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



private theorem c2PointConeDirection_zero (k l : E) (f : Fin 2 → E) :
    c2PointConeDirection k l f 0 = k := by simp [c2PointConeDirection]

private theorem c2PointConeDirection_single (k l : E) (f : Fin 2 → E)
    (j : Fin 2) (s : ℝ) :
    c2PointConeDirection k l f (Pi.single j s) = k + s • f j + (s ^ 2 / 2) • l := by
  fin_cases j <;> simp [c2PointConeDirection, Pi.single_apply]



private theorem hasDerivAt_c2PointConeDirection_single (k l : E) (f : Fin 2 → E) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => c2PointConeDirection k l f (Pi.single j s)) (f j) 0 := by
  have h : HasDerivAt (fun s : ℝ => k + s • f j + (s ^ 2 / 2) • l)
      ((1 : ℝ) • f j + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2) • l) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (f j)).const_add k).add
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).smul_const l)
  have hv : (1 : ℝ) • f j + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2) • l = f j := by norm_num
  rw [hv] at h
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => c2PointConeDirection_single k l f j s)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)



variable {S}







variable (S)





variable {S}

/-- Literal initial vector equality in the preferred chart proves equality
with the actual maxGeo, including its arbitrary total extension values. -/
private theorem c2_famC_preferred_point (p : X) (v : E) :
    S.famC (chartAt E p) 0 (chartAt E p p, v) = S.maxGeo p v 0 := by
  change S.maxGeo ((chartAt E p).symm (chartAt E p p))
    (trD (chartAt E p) (chartAt E ((chartAt E p).symm (chartAt E p p)))
      ((chartAt E p).symm (chartAt E p p)) v) 0 = S.maxGeo p v 0
  rw [(chartAt E p).left_inv (mem_chart_source E p), trD_self (mem_chart_source E p)]
  rfl





/-- At EVERY actual legal time of the central maxGeo, its actual family has
an actual C1 local-flow representative, supplied by proved flow propagation. -/
private theorem c2PointCone_locRep (p : X) (k : E) {t : ℝ} (ht : t ∈ S.maxDom p k 0) :
    S.LocRep (chartAt E p) 0 t (chartAt E p p, k) := by
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec p k 0
  have hs : S.maxGeo p k 0 0 ∈ (chartAt E p).source := by
    rw [hp]
    exact mem_chart_source E p
  have hder : deriv (fun r => chartAt E p (S.maxGeo p k 0 r)) 0 = k := by
    simpa only [vel, hp] using hv
  have h := (S.locRep_along (chart_mem_atlas E p) hm.1 h0 hs).2 t ht
  rw [hp, hder] at h
  exact h

/-- The angular derivative is an ACTUAL Jacobi field on the ENTIRE actual
maximal domain. Its initial data are computed from the actual phase endpoint
map, not postulated. This assertion does not require any null/frame hypothesis. -/
private theorem __p2m_sourceProof_0cd369f98db4803f (p : X) (k l : E) (f : Fin 2 → E) (j : Fin 2) :
    S.IsJacobiAlong (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l f j) (S.maxDom p k 0) ∧
      S.c2PointConeAngularJ p k l f j 0 = 0 ∧
      S.covDA (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l f j) 0 = f j := by
  let e : OpenPartialHomeomorph X E := chartAt E p
  let zc : ℝ → E × E := fun s => (e p, c2PointConeDirection k l f (Pi.single j s))
  have he : e ∈ atlas E X := chart_mem_atlas E p
  have hp : p ∈ e.source := mem_chart_source E p
  have hz0 : zc 0 = (e p, k) := by simp [zc, c2PointConeDirection_zero]
  have hzc : ContDiffOn ℝ 1 zc (Ioo (-1 : ℝ) 1) := by
    have heq : zc = fun s : ℝ => (e p, k + s • f j + (s ^ 2 / 2) • l) :=
      funext fun s => congrArg (fun v : E => (e p, v)) (c2PointConeDirection_single k l f j s)
    rw [heq]
    exact (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => (e p, k + s • f j + (s ^ 2 / 2) • l))).contDiffOn
  have hdzc : deriv zc 0 = (0, f j) :=
    ((hasDerivAt_const (0 : ℝ) (e p)).prodMk
      (hasDerivAt_c2PointConeDirection_single k l f j)).deriv
  have hG : S.famC e 0 (e p, k) = S.maxGeo p k 0 := c2_famC_preferred_point p k
  have hJ : (varField (fun s => S.famC e 0 (zc s))) = S.c2PointConeAngularJ p k l f j := rfl
  have h0 : (0 : ℝ) ∈ S.maxDom p k 0 := (S.maxGeo_spec p k 0).1
  have hG0 : S.famC e 0 (e p, k) 0 = p := by rw [hG]; exact (S.maxGeo_spec p k 0).2.1
  have hsrc0 : S.famC e 0 (e p, k) 0 ∈ e.source := by rw [hG0]; exact hp
  have hY0 : fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 0) (e p, k) =
      ContinuousLinearMap.id ℝ (E × E) :=
    fderiv_eq_id_of_eqOn (e.open_target.prod isOpen_univ)
      (fun q hq => phaseRead_famC_init he hq.1) ⟨e.map_source hp, mem_univ _⟩
  have hPR0 : phaseRead e (S.famC e 0) (e p, k) 0 = (e p, k) :=
    phaseRead_famC_init he (e.map_source hp)
  have hvar0 := (c2PointCone_locRep p k h0).variation he hsrc0 (by norm_num : (0 : ℝ) < 1) hzc hz0
  have hjac : S.IsJacobiAlong (S.famC e 0 (e p, k))
      (varField (fun s => S.famC e 0 (zc s))) (S.maxDom p k 0) := by
    intro t ht
    exact ((c2PointCone_locRep p k ht).variation (chart_mem_atlas E _)
      (mem_chart_source E _) (by norm_num : (0 : ℝ) < 1) hzc hz0).1
  have hrepJ0 : rep e (S.famC e 0 (e p, k))
      (varField (fun s => S.famC e 0 (zc s))) 0 = 0 := by
    have h := hvar0.2.2.1
    rw [hdzc, hY0] at h
    exact h.trans (by simp)
  have hrepDJ0 : rep e (S.famC e 0 (e p, k))
      (S.covDA (S.famC e 0 (e p, k)) (varField (fun s => S.famC e 0 (zc s)))) 0 = f j := by
    have h := hvar0.2.2.2
    rw [hdzc, hY0, hPR0] at h
    exact h.trans (by simp)
  have hrep0 : ∀ V : ℝ → E, rep e (S.famC e 0 (e p, k)) V 0 = V 0 := by
    intro V
    simp only [rep, hG0]
    rw [trD_self hp]
    rfl
  rw [hrep0] at hrepJ0 hrepDJ0
  rw [hG] at hjac hrepDJ0
  rw [hJ] at hjac hrepJ0 hrepDJ0
  exact ⟨hjac, hrepJ0, hrepDJ0⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_0cd369f98db4803f) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_0cd369f98db4803f
