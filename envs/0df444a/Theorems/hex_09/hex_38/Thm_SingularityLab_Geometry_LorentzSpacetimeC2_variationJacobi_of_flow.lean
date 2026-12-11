-- Prove2me | Theorems.hex_09.hex_38.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_variationJacobi_of_flow
-- name    : SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T10:04:57.354701+00:00
-- url     : https://prove2.me/theorems/0938ea34-3551-5861-8f74-4b2eca864c84
-- title:
--   variationJacobi of flow
-- statement:
--   **Actual variations of `X`-valued phase families are SG-20 Jacobi fields.**
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
--     {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
--     [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
--     {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₀ ε : ℝ}
--     {V : Set (E × E)} {Φ : ℝ × E × E → E × E},
--     (S.metric e he).IsC1PhaseFlow t₀ ε V Φ →
--       (∀ z ∈ V,
--           ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasFDerivAt (fun q => Φ (t, q)) (SingularityLab.Geometry.initDeriv Φ t z) z) →
--         (∀ z ∈ V, SingularityLab.Geometry.initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E)) →
--           (∀ z ∈ V,
--               ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
--                 ∀ (h : E × E),
--                   HasDerivAt (fun τ => (SingularityLab.Geometry.initDeriv Φ τ z) h)
--                     ((fderiv ℝ (S.metric e he).geodesicField (Φ (t, z))) ((SingularityLab.Geometry.initDeriv Φ t z) h))
--                     t) →
--             ∀ {zc : ℝ → E × E} {δ : ℝ},
--               0 < δ →
--                 (∀ s ∈ Set.Ioo (-δ) δ, zc s ∈ V) →
--                   ContDiffOn ℝ 1 zc (Set.Ioo (-δ) δ) →
--                     (∀ s ∈ Set.Ioo (-δ) δ,
--                         S.IsSpacetimeGeodesic (SingularityLab.Geometry.phaseCurve e Φ (zc s))
--                           (Set.Ioo (t₀ - ε) (t₀ + ε))) ∧
--                       S.IsJacobiAlong (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                           (SingularityLab.Geometry.varField fun s => SingularityLab.Geometry.phaseCurve e Φ (zc s))
--                           (Set.Ioo (t₀ - ε) (t₀ + ε)) ∧
--                         (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
--                             SingularityLab.Geometry.rep e (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                   (SingularityLab.Geometry.varField fun s =>
--                                     SingularityLab.Geometry.phaseCurve e Φ (zc s))
--                                   t =
--                                 SingularityLab.Geometry.varPos Φ zc t ∧
--                               SingularityLab.Geometry.rep e (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                   (S.covDA (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                     (SingularityLab.Geometry.varField fun s =>
--                                       SingularityLab.Geometry.phaseCurve e Φ (zc s)))
--                                   t =
--                                 SingularityLab.Geometry.varVel Φ zc t +
--                                   (((S.metric e he).Γ (Φ (t, zc 0)).1) (Φ (t, zc 0)).2)
--                                     (SingularityLab.Geometry.varPos Φ zc t)) ∧
--                           SingularityLab.Geometry.rep e (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                 (SingularityLab.Geometry.varField fun s => SingularityLab.Geometry.phaseCurve e Φ (zc s))
--                                 t₀ =
--                               (deriv zc 0).1 ∧
--                             SingularityLab.Geometry.rep e (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                   (S.covDA (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                     (SingularityLab.Geometry.varField fun s =>
--                                       SingularityLab.Geometry.phaseCurve e Φ (zc s)))
--                                   t₀ =
--                                 (deriv zc 0).2 + (((S.metric e he).Γ (zc 0).1) (zc 0).2) (deriv zc 0).1 ∧
--                               ∀ e' ∈ atlas E X,
--                                 SingularityLab.Geometry.phaseCurve e Φ (zc 0) t₀ ∈ e'.source →
--                                   SingularityLab.Geometry.rep e' (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                         (SingularityLab.Geometry.varField fun s =>
--                                           SingularityLab.Geometry.phaseCurve e Φ (zc s))
--                                         t₀ =
--                                       (SingularityLab.Geometry.trD e e'
--                                           (SingularityLab.Geometry.phaseCurve e Φ (zc 0) t₀))
--                                         (deriv zc 0).1 ∧
--                                     SingularityLab.Geometry.rep e' (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                         (S.covDA (SingularityLab.Geometry.phaseCurve e Φ (zc 0))
--                                           (SingularityLab.Geometry.varField fun s =>
--                                             SingularityLab.Geometry.phaseCurve e Φ (zc s)))
--                                         t₀ =
--                                       (SingularityLab.Geometry.trD e e'
--                                           (SingularityLab.Geometry.phaseCurve e Φ (zc 0) t₀))
--                                         ((deriv zc 0).2 + (((S.metric e he).Γ (zc 0).1) (zc 0).2) (deriv zc 0).1)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2PhaseVariation.lean, SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow, lines 36–133. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2PhaseVariation.lean#L36-L133. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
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
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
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
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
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
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × (E × E) → E × E}

theorem SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    (hY : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z)
    (hY0 : ∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E))
    (hYd : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
      HasDerivAt (fun τ => initDeriv Φ τ z h)
        (fderiv ℝ (S.metric e he).geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzV : ∀ s ∈ Ioo (-δ) δ, zc s ∈ V)
    (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ)) :
    (∀ s ∈ Ioo (-δ) δ,
      S.IsSpacetimeGeodesic (phaseCurve e Φ (zc s)) (Ioo (t₀ - ε) (t₀ + ε))) ∧
    S.IsJacobiAlong (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))
      (Ioo (t₀ - ε) (t₀ + ε)) ∧
    (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t =
        varPos Φ zc t ∧
      rep e (phaseCurve e Φ (zc 0))
          (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t =
        varVel Φ zc t + (S.metric e he).Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
    rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
      (deriv zc 0).1 ∧
    rep e (phaseCurve e Φ (zc 0))
        (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
      (deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 ∧
    ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
      phaseCurve e Φ (zc 0) t₀ ∈ e'.source →
      rep e' (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
        trD e e' (phaseCurve e Φ (zc 0) t₀) (deriv zc 0).1 ∧
      rep e' (phaseCurve e Φ (zc 0))
          (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
        trD e e' (phaseCurve e Φ (zc 0) t₀)
          ((deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1) := by sorry
