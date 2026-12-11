-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn.trans_causIn_open
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:43:11.147935+00:00
-- url     : https://prove2.me/submissions/d9f427fd-4e6c-460e-bf77-2a845e6235c2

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
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec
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
import Definitions.hex_6f.hex_83.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_57.hex_0d.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCoreHelpers
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_c9.hex_82.Def_SingularityLab_C2ProofContext_Geometry_C2CausalHorizonBase
import Definitions.hex_4a.hex_1b.Def_SingularityLab_C2ProofContext_Geometry_C2CausalLengthBase
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_7a.hex_9f.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_ec.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2PastRayAppend
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_f6.hex_42.Def_SingularityLab_C2ProofContext_Geometry_C2TimeReverse
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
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
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_e8.hex_39.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2LocalChart_exists_radial_neighborhood_in
import Theorems.hex_42.hex_9b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_ChronIn_eventually_right_in
import Theorems.hex_38.hex_93.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_TLPiece_comp_affine
import Theorems.hex_7f.hex_bf.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_localComparisonAt_exists
import Theorems.hex_f6.hex_99.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pwc2_restrict
import Theorems.hex_63.hex_17.Thm_SingularityLab_Geometry_PWC2_joinIn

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
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
end SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace SG27Cone

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT











end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}





private theorem coneT.c0 {y u : E} (h : S.coneT e he y u) : S.coneC0 e he y u := ⟨h.1.le, h.2.le⟩



private theorem coneT.coneC {y u : E} (h : S.coneT e he y u) : S.coneC e he y u :=
  ⟨by rintro rfl; simp [coneT] at h, h.1.le, h.2.le⟩























end LorentzSpacetimeC2







end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace PWC2

variable {Y : Type*} {Q Q' : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b : ℝ}

private theorem lt (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) : a < b := by
  induction h with
  | piece σ hσ _ => exact hQ _ _ _ hσ
  | trans _ _ h₁ h₂ => exact h₁.trans h₂



end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Generic continuity of a finite `PWC2` concatenation, assuming each piece is continuous. -/
private theorem pwc2_continuousOn {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ σ s t, Q σ s t → s < t)
    (hC : ∀ σ s t, Q σ s t → ContinuousOn σ (Icc s t))
    (h : PWC2 Q c a b) : ContinuousOn c (Icc a b) := by
  induction h with
  | piece σ hσ heq => exact (hC _ _ _ hσ).congr heq
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab : a ≤ b := h₁.lt hQ |>.le
    have hbd : b ≤ d := h₂.lt hQ |>.le
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact ih₁.union_of_isClosed ih₂ isClosed_Icc isClosed_Icc



/-- Continuity of one actual C² causal piece. -/
private theorem CCPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt

/-- Continuity of one actual C² timelike piece. -/
private theorem TLPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt

/-- A finite piecewise actual C² causal curve is continuous on its full closed parameter segment. -/
private theorem IsPWFutureCausalC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureCausalC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => CCPiece.continuousOn hσ) h

/-- Restrict a finite piecewise actual C² causal curve to a strictly shorter closed segment. -/
private theorem IsPWFutureCausalC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureCausalC2 c s t := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb

/-- A finite piecewise actual C² timelike curve is continuous on its full closed parameter segment. -/
private theorem IsPWFutureTimelikeC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureTimelikeC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => TLPiece.continuousOn hσ) h

/-- Restrict a finite piecewise actual C² timelike curve to a strictly shorter closed segment. -/
private theorem IsPWFutureTimelikeC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureTimelikeC2 c s t := by
  unfold IsPWFutureTimelikeC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb



































variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}





















private theorem radial_tlPiece (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hT : S.coneT e he (e x) (logVec e Φ x y)) : S.TLPiece (S.radialC e Φ x y) 0 1 := by
  refine ⟨zero_lt_one, fun s hs => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := radial_piece_aux hD hκ hL hR hG hx hy hT.coneC hs
  refine ⟨h1, h2, ?_, h4⟩
  rw [radial_gA hD hκ hL hR hG hx hy hs]; exact hT.1





















end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

namespace PWC2



end PWC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}





/-- Two actual timelike connections inside one set compose inside that same set. -/
private theorem ChronIn.trans {R : Set X} {x y z : X}
    (h₁ : S.ChronIn R x y) (h₂ : S.ChronIn R y z) : S.ChronIn R x z := by
  obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := h₁
  obtain ⟨d, u, v, hd, hdu, hdv, hdR⟩ := h₂
  have hshift : ∀ σ a b m, S.TLPiece σ a b →
      S.TLPiece (fun t => σ (t + m)) (a - m) (b - m) := by
    intro σ a b m hσ
    simpa only [one_mul, div_one] using hσ.comp_affine (l := 1) (m := m) one_pos
  obtain ⟨q, hq, hq0, hq1, hqR⟩ := PWC2.joinIn (fun _ _ _ hσ => hσ.1) hshift
    hc hd (hcb.trans hdu.symm) hcR hdR
  exact ⟨q, a, b + (v - u), hq, hq0.trans hca, hq1.trans hdv, hqR⟩







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



/-- A true timelike log relation between these close endpoints gives an actual
PW timelike connector contained in G, with its displayed exact endpoints. -/
private theorem C2LocalChart.chronIn_of_logRelT_radial_in {p : X} (L : S.C2LocalChart p)
    {r : ℝ} (hrri : r ≤ L.ri) {G : Set X}
    (hrad : ∀ x ∈ chartBallSet L.e (L.e p) r, ∀ y ∈ chartBallSet L.e (L.e p) r,
      ∀ s ∈ Icc (0 : ℝ) 1, S.radialC L.e L.Φ x y s ∈ G)
    {x y : X} (hx : x ∈ chartBallSet L.e (L.e p) r)
    (hy : y ∈ chartBallSet L.e (L.e p) r) (hrel : S.logRelT L.e L.he L.Φ x y) :
    S.ChronIn G x y := by
  rcases L.hcmp.1 with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hGauss,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hxU : x ∈ chartBallSet L.e (L.e p) L.ri :=
    ⟨hx.1, Metric.ball_subset_ball hrri hx.2⟩
  have hyU : y ∈ chartBallSet L.e (L.e p) L.ri :=
    ⟨hy.1, Metric.ball_subset_ball hrri hy.2⟩
  obtain ⟨hstart, hstop⟩ := radial_ends hD hLog (hUR hxU) (hUR hyU)
  exact ⟨S.radialC L.e L.Φ x y, 0, 1,
    PWC2.piece _ (radial_tlPiece hD hκ hLog hR hGauss (hUR hxU) (hUR hyU) hrel)
      (fun _ _ => rfl), hstart, hstop, hrad x hx y hy⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}





private theorem isOpen_chronInFuture {G : Set X} (hG : IsOpen G) (x : X) :
    IsOpen {y | S.ChronIn G x y} :=
  isOpen_iff_mem_nhds.mpr (fun y hy => hy.eventually_right_in hG)








end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

private theorem ChronIn.__p2m_sourceProof_f6d8bf0514431560 {O : Set X} (hO : IsOpen O) {x y z : X}
    (h₁ : S.ChronIn O x y) (h₂ : S.CausIn O y z) : S.ChronIn O x z := by
  classical
  rcases h₂ with rfl | ⟨c,a,b,hc,rfl,rfl,hcO⟩
  · exact h₁
  have hab := hc.lt (fun _ _ _ hσ => hσ.1)
  have hcc := hc.continuousOn
  by_contra hcon
  set A := {t | t ∈ Icc a b ∧ ¬ S.ChronIn O x (c t)}
  have hAc : IsClosed A := by
    have hpre := hcc.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_chronInFuture (S := S) hO x).isClosed_compl
    have hAeq : A = Icc a b ∩ c ⁻¹' {u | S.ChronIn O x u}ᶜ := by ext t; simp [A]
    rw [hAeq]
    exact hpre
  have hAne : A.Nonempty := ⟨b, ⟨hab.le,le_rfl⟩, hcon⟩
  have hAb : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set ts := sInf A
  have htsA : ts ∈ A := hAc.csInf_mem hAne hAb
  have hats : a < ts := lt_of_le_of_ne htsA.1.1 fun h => htsA.2 (h ▸ h₁)
  have hbefore : ∀ t ∈ Ico a ts, S.ChronIn O x (c t) := by
    intro t ht
    by_contra hn
    exact absurd (csInf_le hAb ⟨⟨ht.1,ht.2.le.trans htsA.1.2⟩,hn⟩) (not_le.2 ht.2)
  let e := chartAt E (c ts)
  have he : e ∈ atlas E X := chart_mem_atlas E (c ts)
  obtain ⟨ρ,κ,ro,ri,Φ,hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E (c ts))
  let L : S.C2LocalChart (c ts) := ⟨e, he, ρ, κ, ro, ri, Φ, hcmp⟩
  obtain ⟨r, hr, hrri, hrad⟩ := L.exists_radial_neighborhood_in hO (hcO ts htsA.1)
  rcases hcmp with ⟨hdata,hv,hq,hspc,hspt,hpwc,hpwt,hconn,hrmax⟩
  rcases hdata with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO₀,hpU₀,hUR₀,hT,hlegal⟩
  have hsmall : chartBallSet e (e (c ts)) r ⊆ chartBallSet e (e (c ts)) ri :=
    fun u hu => ⟨hu.1, Metric.ball_subset_ball hrri hu.2⟩
  have hUO : IsOpen (chartBallSet e (e (c ts)) r) := e.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : c ts ∈ chartBallSet e (e (c ts)) r :=
    ⟨mem_chart_source E (c ts), Metric.mem_ball_self hr⟩
  have hUR : chartBallSet e (e (c ts)) r ⊆ chartBallSet e (e (c ts)) ro :=
    hsmall.trans hUR₀
  have hconnSmall := fun x (hx : x ∈ chartBallSet e (e (c ts)) r)
      y (hy : y ∈ chartBallSet e (e (c ts)) r) => hconn x (hsmall hx) y (hsmall hy)
  have hcont := hcc ts htsA.1
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin (hUO.mem_nhds hpU))
  let t₁ := max a (ts-δ/2)
  have hat₁ : a ≤ t₁ := le_max_left _ _
  have ht₁s : t₁ < ts := max_lt hats (by linarith)
  have hseg : ∀ t ∈ Icc t₁ ts, c t ∈ chartBallSet e (e (c ts)) r := by
    intro t ht
    apply hδU
    refine ⟨?_,⟨hat₁.trans ht.1,ht.2.trans htsA.1.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,le_max_right a (ts-δ/2)]
  obtain ⟨d,a',b',hd,hda,hdb,hdO⟩ := hbefore t₁ ⟨hat₁,ht₁s⟩
  have hab' := hd.lt (fun _ _ _ hσ => hσ.1)
  have hdU : d b' ∈ chartBallSet e (e (c ts)) r := by
    rw [hdb]
    exact hseg t₁ ⟨le_rfl,ht₁s.le⟩
  obtain ⟨δ',hδ',hδ'U⟩ := Metric.mem_nhdsWithin_iff.1
    ((hd.continuousOn b' ⟨hab'.le,le_rfl⟩).preimage_mem_nhdsWithin (hUO.mem_nhds hdU))
  let a'' := max ((a'+b')/2) (b'-δ'/2)
  have ha'a'' : a' < a'' := lt_of_lt_of_le (by linarith : a' < (a'+b')/2) (le_max_left _ _)
  have ha''b' : a'' < b' := max_lt (by linarith) (by linarith)
  have hdseg : ∀ t ∈ Icc a'' b', d t ∈ chartBallSet e (e (c ts)) r := by
    intro t ht
    apply hδ'U
    refine ⟨?_,⟨ha'a''.le.trans ht.1,ht.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,le_max_right ((a'+b')/2) (b'-δ'/2)]
  have hqU := hdseg a'' ⟨le_rfl,ha''b'.le⟩
  have hlocalT : S.ChronIn (chartBallSet e (e (c ts)) ro) (d a'') (c t₁) :=
    ⟨d,a'',b',hd.restrict ha'a''.le ha''b' le_rfl,rfl,hdb,
      fun t ht => hUR (hdseg t ht)⟩
  have hrelT := ((hconnSmall (d a'') hqU (c t₁) (hseg t₁ ⟨le_rfl,ht₁s.le⟩)).1).2 hlocalT
  have hrelEnd := (hpwc (d a'') (hUR hqU) c t₁ ts
    (hc.restrict hat₁ ht₁s htsA.1.2) (fun t ht => hUR (hseg t ht)) hrelT.c0).2.2.2 hrelT
  have hlast : S.ChronIn O (d a'') (c ts) :=
    L.chronIn_of_logRelT_radial_in hrri hrad hqU hpU hrelEnd
  have hfirst : S.ChronIn O x (d a'') :=
    ⟨d,a',a'',hd.restrict le_rfl ha'a'' ha''b'.le,hda,rfl,
      fun t ht => hdO t ⟨ht.1, ht.2.trans ha''b'.le⟩⟩
  exact htsA.2 (hfirst.trans hlast)

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn.__p2m_sourceProof_f6d8bf0514431560) := @SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn.__p2m_sourceProof_f6d8bf0514431560
