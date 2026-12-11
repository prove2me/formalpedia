-- Prove2me | solution 1 for SingularityLab.Geometry.c2_head_cell_construction
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:30:50.472779+00:00
-- url     : https://prove2.me/submissions/6c432282-2e5d-46b1-9751-b72a903e0a68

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
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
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
import Definitions.hex_22.hex_db.Def_SingularityLab_C2ProofContext_Geometry_C2ChartCorrectionPhase
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_91.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_ChartCausal
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_d0.hex_da.Def_SingularityLab_C2ProofContext_Geometry_ExpMap
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_da.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_GeodesicFlow
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_94.hex_ad.Def_SingularityLab_C2ProofContext_Geometry_LocalCausal
import Definitions.hex_0c.hex_df.Def_SingularityLab_C2ProofContext_Geometry_LocalCausalChart
import Definitions.hex_17.hex_40.Def_SingularityLab_C2ProofContext_Geometry_LocalNormal
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_53.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_NullNormalPair
import Definitions.hex_69.hex_1c.Def_SingularityLab_C2ProofContext_Geometry_NullSurface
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
import Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_a8.hex_20.Def_SingularityLab_C2ProofContext_Geometry_SG35Chart
import Definitions.hex_71.hex_cd.Def_SingularityLab_C2ProofContext_Geometry_SG35Head
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_50.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG39Main
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_c0.hex_05.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c1Along_of_parallel
import Theorems.hex_05.hex_87.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_contDiffAt_radialZeta
import Theorems.hex_4f.hex_ce.Thm_SingularityLab_Geometry_SG35Spec_head_aux
import Theorems.hex_a2.hex_73.Thm_SingularityLab_Geometry_SG40Spec_head_box
import Theorems.hex_1c.hex_4b.Thm_SingularityLab_Geometry_c2_chartCorr_phase_box
import Theorems.hex_3a.hex_f9.Thm_SingularityLab_Geometry_c2_exists_global_c1_extension_on_cell
import Theorems.hex_57.hex_a7.Thm_SingularityLab_Geometry_c2_head_profile_margin
import Theorems.hex_a6.hex_5e.Thm_SingularityLab_Geometry_c2_surface_head_first_zero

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
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.PlaneWave
end SingularityLab.Geometry.PlaneWave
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
namespace SingularityLab.Geometry.SG32Spec
end SingularityLab.Geometry.SG32Spec
namespace SingularityLab.Geometry.SG33Spec
end SingularityLab.Geometry.SG33Spec
namespace SingularityLab.Geometry.SG34Spec
end SingularityLab.Geometry.SG34Spec
namespace SingularityLab.Geometry.SG35Chart
end SingularityLab.Geometry.SG35Chart
namespace SingularityLab.Geometry.SG35Spec
end SingularityLab.Geometry.SG35Spec
namespace SingularityLab.Geometry.SG36Spec
end SingularityLab.Geometry.SG36Spec
namespace SingularityLab.Geometry.SG37Spec
end SingularityLab.Geometry.SG37Spec
namespace SingularityLab.Geometry.SG38Spec
end SingularityLab.Geometry.SG38Spec
namespace SingularityLab.Geometry.SG39Spec
end SingularityLab.Geometry.SG39Spec
namespace SingularityLab.Geometry.SG40Spec
end SingularityLab.Geometry.SG40Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.ForwardHalfPlateauAverage
end SingularityLab.MatrixODE.ForwardHalfPlateauAverage
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
end SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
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
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.UNData
end SingularityLab.Geometry.LorentzMetric.UNData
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
namespace SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.CLIn
end SingularityLab.Geometry.LorentzSpacetime.CLIn
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.CausLen
end SingularityLab.Geometry.LorentzSpacetime.CausLen
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover
end SingularityLab.Geometry.LorentzSpacetime.CausalCover
namespace SingularityLab.Geometry.LorentzSpacetime.Chain
end SingularityLab.Geometry.LorentzSpacetime.Chain
namespace SingularityLab.Geometry.LorentzSpacetime.ChartC
end SingularityLab.Geometry.LorentzSpacetime.ChartC
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.ChartT
end SingularityLab.Geometry.LorentzSpacetime.ChartT
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg
end SingularityLab.Geometry.LorentzSpacetime.GSeg
namespace SingularityLab.Geometry.LorentzSpacetime.HyperData
end SingularityLab.Geometry.LorentzSpacetime.HyperData
namespace SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
end SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzSpacetime.IsAchronal
end SingularityLab.Geometry.LorentzSpacetime.IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
end SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetime.IsPiece
end SingularityLab.Geometry.LorentzSpacetime.IsPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart
end SingularityLab.Geometry.LorentzSpacetime.LCChart
namespace SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
end SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.PastRay
end SingularityLab.Geometry.LorentzSpacetime.PastRay
namespace SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.TL
end SingularityLab.Geometry.LorentzSpacetime.TL
namespace SingularityLab.Geometry.LorentzSpacetime.TLs
end SingularityLab.Geometry.LorentzSpacetime.TLs
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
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
namespace SingularityLab.Geometry.SG40Spec.GluedData
end SingularityLab.Geometry.SG40Spec.GluedData
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
namespace SingularityLab.Geometry.LorentzMetric.UNData.mk
end SingularityLab.Geometry.LorentzMetric.UNData.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetime.Chain.mk
end SingularityLab.Geometry.LorentzSpacetime.Chain.mk
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
end SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
end SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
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

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)













































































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




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology Manifold Function LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- A genuine C1Along field on an actual geodesic gives a global C¹ representative for EACH
constructed atlas cell. The source cover and cell inclusion are the finite subdivision's
actual conclusions. No chart-extension provider is required. -/
private theorem c2_chart_representative_extension (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {L : ℝ → E} {a b : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (hL : C1Along γ L I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hI : Icc a b ⊆ I) (hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source) :
    ∃ Le : ℝ → E, ContDiff ℝ 1 Le ∧ HasCompactSupport Le ∧
      EqOn Le (rep e γ L) (Icc a b) ∧
      ∀ t ∈ Icc a b, Le =ᶠ[𝓝 t] rep e γ L := by
  apply c2_exists_global_c1_extension_on_cell
  intro t ht
  exact (S.contDiffAt_radialZeta hγ hL he (hI ht) (hsrc t ht)).snd

/-- The actual null partner normalization becomes the SG40 chart normalization on the cell.
The representative extension agrees with the physical field; γ's velocity is not replaced.
-/
private theorem c2_chart_extension_normalization (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {L Le : ℝ → E} {a b : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hI : Icc a b ⊆ I) (hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source)
    (hLe : EqOn Le (rep e γ L) (Icc a b))
    (hn : ∀ t ∈ I, S.gA γ L (vel γ) t = -1) :
    ∀ t ∈ Icc a b, (S.metric e he).g (e (γ t)) (Le t)
      (deriv (fun r => e (γ r)) t) = -1 := by
  intro t ht
  rw [hLe ht, deriv_chart (hγ.curveDiffAt S (hI ht)) he (hsrc t ht)]
  rw [← S.gA_chart he (hsrc t ht)]
  exact hn t (hI ht)

/-- For a genuine null frame the parallel partner supplies BOTH the C¹ regularity and the
normalization, so no new unproved field inputs remain at this step. -/
private theorem c2_nullFrame_chart_partner_extension (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {L : ℝ → E} {d : ℕ} {screen : Fin d → ℝ → E}
    (F : S.IsNullFrameAlong γ L screen I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ}
    (hI : Icc a b ⊆ I) (hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source) :
    ∃ Le : ℝ → E, ContDiff ℝ 1 Le ∧ HasCompactSupport Le ∧
      EqOn Le (rep e γ L) (Icc a b) ∧
      (∀ t ∈ Icc a b, Le =ᶠ[𝓝 t] rep e γ L) ∧
      ∀ t ∈ Icc a b, (S.metric e he).g (e (γ t)) (Le t)
        (deriv (fun r => e (γ r)) t) = -1 := by
  obtain ⟨Le, hC1, hcpt, heq, hnear⟩ := c2_chart_representative_extension S F.geod
    (S.c1Along_of_parallel F.geod F.parallel_l) he hI hsrc
  refine ⟨Le, hC1, hcpt, heq, hnear,
    c2_chart_extension_normalization S F.geod he hI hsrc heq ?_⟩
  intro t ht
  change (S.met (γ t)).g (chartAt E (γ t) (γ t)) (L t) (vel γ t) = -1
  rw [(S.met (γ t)).symm (S.met_mem_U (γ t))]
  exact F.cross t ht



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}





































private theorem normalGeo_spec :
    (0 : ℝ) ∈ normalDom S σ ℓ u₀ ∧ normalGeo S σ ℓ u₀ 0 = σ u₀ ∧
      vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ ∧
      S.IsMaximalSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  let hm := S.maxGeo_spec (σ u₀) (ℓ u₀) 0
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩













































end SG32Spec

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Actual canonical corrected small head, including its EXACT same-surface moved start.
No raw-phase/negative-margin/TLPiece/Chron provider is used. -/
private theorem __p2m_sourceProof_372fce8f2c0c8df7 (S : LorentzSpacetimeC2 E X)
    {d k : ℕ} (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {n : ℝ → E} {screen : Fin k → ℝ → E}
    (F : S.IsNullFrameAlong (normalGeo S σ ell u₀) n screen (normalDom S σ ell u₀))
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hscr : ∀ t ∈ normalDom S σ ell u₀,
      S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0)
    {Q ν : ℝ → ℝ} {avg : ℝ} (havg : avg < 0)
    (hQ : ∀ t ∈ Ioo 0 τ, Q t = famSecond S (fun s t => headVar S σ ell u₀ w V₁ τ s t) t)
    (hν : ∀ t ∈ Icc 0 τ, ν t = ν 0 + 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg))
    (hν0 : ν 0 = 0) :
    ∃ (Le : ℝ → E) (νe : ℝ → ℝ) (ρ : ℝ),
      ContDiff ℝ 1 Le ∧ EqOn Le (rep (chartAt E (σ u₀)) (normalGeo S σ ell u₀) n) (Icc 0 τ) ∧
      ContDiff ℝ 1 νe ∧ EqOn νe ν (Icc 0 τ) ∧ 0 < ρ ∧ 0 < -avg / 4 ∧
      let e := chartAt E (σ u₀)
      let C : ℝ → ℝ → X := chartCorr e (fun s t => headVar S σ ell u₀ w V₁ τ s t) νe Le
      let velC : ℝ → ℝ → E := fun s t =>
        c2ChartCorrVelocity e (fun s t => headVar S σ ell u₀ w V₁ τ s t) νe Le (s, t)
      (∀ s : ℝ, |s| < ρ → C s 0 = σ (u₀ + s • w)) ∧
      (∀ s : ℝ, |s| ≤ ρ → ∀ t ∈ Icc 0 τ, C s t ∈ e.source) ∧
      ContinuousOn (fun p : ℝ × ℝ => e (C p.1 p.2)) (Icc (-ρ) ρ ×ˢ Icc 0 τ) ∧
      ContinuousOn (fun p : ℝ × ℝ => velC p.1 p.2) (Icc (-ρ) ρ ×ˢ Icc 0 τ) ∧
      (∀ t ∈ Icc 0 τ,
        (fun r => headVar S σ ell u₀ w V₁ τ 0 r) =ᶠ[𝓝 t] normalGeo S σ ell u₀ ∧
        C 0 t = normalGeo S σ ell u₀ t ∧
        ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
        ContinuousAt (fun p : ℝ × ℝ => e (C p.1 p.2)) (0, t) ∧
        ContinuousAt (fun p : ℝ × ℝ => velC p.1 p.2) (0, t)) ∧
      ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc 0 τ,
        HasDerivAt (fun r => e (C s r)) (velC s t) t ∧
        ContDiffAt ℝ 1 (fun r => e (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
        (S.metric e (chart_mem_atlas E (σ u₀))).g (e (C s t)) (velC s t) (velC s t) ≤
          -(-avg / 4) * s ^ 2 := by
  let e := chartAt E (σ u₀)
  have he : e ∈ atlas E X := chart_mem_atlas E (σ u₀)
  obtain ⟨h0D, -, -, -⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hτD : τ ∈ normalDom S σ ell u₀ := F.geod.2.1.Icc_subset h0D hbD
    ⟨hτ.le, by linarith⟩
  have hsub : Icc 0 τ ⊆ normalDom S σ ell u₀ := F.geod.2.1.Icc_subset h0D hτD
  obtain ⟨Le, hLe, -, hLeq, -, hn⟩ := c2_nullFrame_chart_partner_extension S F he hsub hsrc
  have hfirst : ∀ t ∈ Ioo 0 τ, famFirst S (fun s r => headVar S σ ell u₀ w V₁ τ s r) t = 0 :=
    c2_surface_head_first_zero S σ ell u₀ w hσ V₁ V₂ τ t₁ b
      hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc hscr
  obtain ⟨νe, hνe, hνeq, -, hκ, δm, hδm, hmargin⟩ :=
    c2_head_profile_margin S σ ell u₀ w hσ V₁ τ hV₁ hτ hτD hsrc F.null hLe hn
      havg hQ hfirst hν
  obtain ⟨η, l, r, D₁, D₂, hη, hl, hr, -, hF0, hbox, hx, hu, -, -⟩ :=
    head_box S σ ell u₀ w hσ V₁ τ hV₁ hτ hτD hsrc
  obtain ⟨ρp, hρp, hρpη, hsource, hread, hvel, hcentral, hkin⟩ :=
    c2_chartCorr_phase_box S he (F := fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (ν := νe) (L := Le) (a := 0) (b := τ) (η := η) (l := l) (r := r) hη hl hr
      (fun s hs t ht => ⟨(hbox s hs t ht).1, (hbox s hs t ht).2.1⟩) hx hu hνe hLe
  obtain ⟨δh, hδh, hhead, -⟩ := head_aux S σ ell u₀ w hσ V₁ τ hV₁ hV0 hτ hτD hsrc
  let ρ : ℝ := min (min ρp δm) δh
  have hρ : 0 < ρ := lt_min (lt_min hρp hδm) hδh
  have hρp' : ρ ≤ ρp := (min_le_left _ _).trans (min_le_left _ _)
  have hρm : ρ ≤ δm := (min_le_left _ _).trans (min_le_right _ _)
  have hρh : ρ ≤ δh := min_le_right _ _
  have hstrip : Icc (-ρ) ρ ×ˢ Icc 0 τ ⊆ Icc (-ρp) ρp ×ˢ Icc 0 τ := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2.trans hρp'⟩, hp.2⟩
  have htime : ∀ t ∈ Icc 0 τ, t ∈ Ioo l r :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨Le, νe, ρ, hLe, hLeq, hνe, hνeq, hρ, hκ, ?_,
    (fun s hs t ht => hsource s (hs.trans hρp') t ht), hread.mono hstrip,
    hvel.mono hstrip, ?_, ?_⟩
  · intro s hs
    have hsη : s ∈ Ioo (-η) η := abs_lt.mp (hs.trans_le (hρp'.trans hρpη))
    have hsδ : s ∈ Ioo (-δh) δh := abs_lt.mp (hs.trans_le hρh)
    have hsrcH : headVar S σ ell u₀ w V₁ τ s 0 ∈ e.source :=
      (hbox s hsη 0 (htime 0 ⟨le_rfl, hτ.le⟩)).1
    have hνe0 : νe 0 = 0 := (hνeq ⟨le_rfl, hτ.le⟩).trans hν0
    have hstart : chartCorr e (fun s t => headVar S σ ell u₀ w V₁ τ s t) νe Le s 0 =
        headVar S σ ell u₀ w V₁ τ s 0 := by
      simp only [chartCorr, hνe0, mul_zero, zero_smul, add_zero]
      exact e.left_inv hsrcH
    exact hstart.trans (hhead.1 s hsδ).1
  · intro t ht
    have hc := hcentral t ht
    have hbase : (fun r => headVar S σ ell u₀ w V₁ τ 0 r) =ᶠ[𝓝 t]
        normalGeo S σ ell u₀ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds (htime t ht)) (fun r hr => hF0 r hr)
    exact ⟨hbase, hc.2.2.2.trans (hF0 t (htime t ht)), hc.1, hc.2.1, hc.2.2.1⟩
  · intro s hs t ht
    have hk := hkin s (hs.trans_le hρp') t ht
    refine ⟨hk.1, hk.2.1, hk.2.2.1, ?_⟩
    rw [← hk.2.2.2]
    exact hmargin s (hs.trans_le hρm) t ht

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_372fce8f2c0c8df7) := @SingularityLab.Geometry.__p2m_sourceProof_372fce8f2c0c8df7
