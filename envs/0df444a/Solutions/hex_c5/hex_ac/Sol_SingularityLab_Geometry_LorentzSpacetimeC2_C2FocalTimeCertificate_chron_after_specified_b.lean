-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.chron_after_specified_b
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:45:39.232067+00:00
-- url     : https://prove2.me/submissions/3efcefd1-78b9-439f-8bfa-9d55ea7aa9da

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
import Definitions.hex_c8.hex_72.Def_SingularityLab_C2Context_Geometry_C2DirectionSphereBundle
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_c5.hex_31.Def_SingularityLab_C2Context_Geometry_C2NullDirectionTransition
import Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal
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
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_7a.hex_9f.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.hex_22.hex_db.Def_SingularityLab_C2ProofContext_Geometry_C2ChartCorrectionPhase
import Definitions.hex_9a.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNormalCompatibility
import Definitions.hex_ad.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNullDirections
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_ef.hex_af.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNormalDirections
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_24.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2DirectionSphereBundle
import Definitions.hex_03.hex_5d.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedCarrierShrink
import Definitions.hex_d7.hex_f1.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedChartRead
import Definitions.hex_93.hex_9e.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedTangent
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_24.hex_b6.Def_SingularityLab_C2ProofContext_Geometry_C2ExpansionFrameInvariant
import Definitions.hex_8e.hex_2f.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleFocalInput
import Definitions.hex_ea.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleNormalData
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_5f.hex_72.Def_SingularityLab_C2ProofContext_Geometry_C2GlobalDirectionScale
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_87.hex_e0.Def_SingularityLab_C2ProofContext_Geometry_C2LocalExpansionRead
import Definitions.hex_7c.hex_c7.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearChartSplice
import Definitions.hex_83.hex_a8.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearJunctionRepair
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_4a.hex_94.Def_SingularityLab_C2ProofContext_Geometry_C2PostFocalAssemblyHelpers
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_a7.hex_4f.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullNormalization
import Definitions.hex_8a.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullRayClassification
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_18.hex_4e.Def_SingularityLab_C2ProofContext_Geometry_C2ThreeBlockGrid
import Definitions.hex_5e.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2ThreeBlockRaw
import Definitions.hex_00.hex_65.Def_SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.hex_1b.hex_3b.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartRepair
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
import Theorems.hex_36.hex_d0.Thm_SingularityLab_Geometry_c2Chron_of_finite_canonical_repairs
import Theorems.hex_6b.hex_ac.Thm_SingularityLab_Geometry_c2ThreeBlockChart_actual_sources
import Theorems.hex_21.hex_0b.Thm_SingularityLab_Geometry_c2ThreeBlockRaw_junctions
import Theorems.hex_7b.hex_88.Thm_SingularityLab_Geometry_c2ThreeBlockTime_strict_cells
import Theorems.hex_0d.hex_0c.Thm_SingularityLab_Geometry_c2_actual_head_radial_junction_data
import Theorems.hex_a7.hex_c1.Thm_SingularityLab_Geometry_c2_actual_three_block_raw_continuous_base
import Theorems.hex_12.hex_ed.Thm_SingularityLab_Geometry_c2_exists_strict_atlas_subdivision
import Theorems.hex_57.hex_97.Thm_SingularityLab_Geometry_c2_final_canonical_node_eq
import Theorems.hex_37.hex_2b.Thm_SingularityLab_Geometry_c2_finite_canonical_centers_future
import Theorems.hex_73.hex_6a.Thm_SingularityLab_Geometry_c2_finite_canonical_families
import Theorems.hex_15.hex_65.Thm_SingularityLab_Geometry_c2_finite_corrected_mismatch_isLittleO
import Theorems.hex_0b.hex_54.Thm_SingularityLab_Geometry_c2_normal_future_small_head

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
namespace SingularityLab.Geometry.C2AtlasScaleCover
end SingularityLab.Geometry.C2AtlasScaleCover
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart
end SingularityLab.Geometry.C2EmbeddedCarrierChart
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
namespace SingularityLab.Geometry.C2AtlasScaleCover.mk
end SingularityLab.Geometry.C2AtlasScaleCover.mk
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
end SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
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
namespace SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
end SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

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

namespace SingularityLab.Geometry

open Set Filter Topology



private theorem c2ClampedNode_eq {N : ℕ} (j : Fin (N + 1)) : c2ClampedNode N j.val = j := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ j.isLt)







private theorem c2ThreeBlockTime_zero {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) : c2ThreeBlockTime u v 0 = 0 := by
  simp [c2ThreeBlockTime]

private theorem c2ThreeBlockTime_first_node {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (j : Fin (N₁ + 1)) :
    c2ThreeBlockTime u v (j.val + 1) = u j := by
  have hne : j.val + 1 ≠ 0 := by omega
  have hle : j.val + 1 ≤ N₁ + 1 := by omega
  have hsub : j.val + 1 - 1 = j.val := by omega
  simp only [c2ThreeBlockTime, if_neg hne, if_pos hle, hsub, c2ClampedNode_eq]

private theorem c2ThreeBlockTime_second_node {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (hjoin : u (Fin.last N₁) = v 0)
    (j : Fin (N₂ + 1)) :
    c2ThreeBlockTime u v (N₁ + 1 + j.val) = v j := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa only [Fin.val_zero, Nat.add_zero, Fin.val_last] using
      (c2ThreeBlockTime_first_node u v (Fin.last N₁)).trans hjoin
  · have hne : N₁ + 1 + j.val ≠ 0 := by omega
    have hgt : ¬ N₁ + 1 + j.val ≤ N₁ + 1 := by omega
    have hsub : N₁ + 1 + j.val - (N₁ + 1) = j.val := by omega
    simp only [c2ThreeBlockTime, if_neg hne, if_neg hgt, hsub, c2ClampedNode_eq]





private theorem c2ThreeBlockTime_endpoints {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) {τ t₁ b : ℝ}
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁)
    (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b) :
    c2ThreeBlockTime u v 0 = 0 ∧ c2ThreeBlockTime u v 1 = τ ∧
      c2ThreeBlockTime u v (N₁ + 1) = t₁ ∧
      c2ThreeBlockTime u v (N₁ + 1 + N₂) = b := by
  have hj : u (Fin.last N₁) = v 0 := hu1.trans hv0.symm
  exact ⟨c2ThreeBlockTime_zero u v, (c2ThreeBlockTime_first_node u v 0).trans hu0,
    (c2ThreeBlockTime_first_node u v (Fin.last N₁)).trans hu1,
    (c2ThreeBlockTime_second_node u v hj (Fin.last N₂)).trans hv1⟩



variable {E : Type*} [NormedAddCommGroup E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]





end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec SG35Spec SG39Spec SG40Spec

variable {Y : Type*}







/-- The active final raw cell really is R₂; the head really is H. -/
private theorem c2ThreeBlockRaw_first_last (H R₁ R₂ : ℝ → ℝ → Y)
    {N₁ N₂ : ℕ} (hN₂ : 0 < N₂) :
    c2ThreeBlockRaw H R₁ R₂ N₁ 0 = H ∧
      c2ThreeBlockRaw H R₁ R₂ N₁ (N₁ + N₂) = R₂ := by
  have hne : N₁ + N₂ ≠ 0 := by omega
  have hgt : ¬ N₁ + N₂ ≤ N₁ := by omega
  constructor
  · simp [c2ThreeBlockRaw]
  · rw [c2ThreeBlockRaw, if_neg hne, if_neg hgt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

private theorem c2_nat_strict_grid_bounds {N : ℕ} {T : ℕ → ℝ}
    (hstep : ∀ i < N, T i < T (i + 1)) :
    ∀ i ≤ N, T 0 ≤ T i ∧ T i ≤ T N := by
  let t : Fin (N + 1) → ℝ := fun i => T i.val
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.2 (fun i => hstep i.val i.isLt)
  intro i hi
  let j : Fin (N + 1) := ⟨i, by omega⟩
  exact ⟨ht.monotone (show (0 : Fin (N + 1)) ≤ j from bot_le), ht.monotone (Fin.le_last j)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}
variable {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}

/-- Actual future-timelike connection to the SPECIFIED post-focal endpoint, with moved
start on the original surface parameterization. Only this normal's initial future value
is used. No completeness assumption is needed for b in the actual domain. -/
private theorem C2FocalTimeCertificate.__p2m_sourceProof_f455201e28452501
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (σ (u₀ + s • ∑ a, F.c a • u a)) (normalGeo S σ ell u₀ b) := by
  let w : Fin d → ℝ := ∑ a, F.c a • u a
  let γ := normalGeo S σ ell u₀
  let I := normalDom S σ ell u₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hscreen, hV0, hV12, hV2b, hSI⟩ := F.negative_index b hbD htb
  obtain ⟨-, τ, hτ, hτt, hτD, hsrc₀⟩ := c2_normal_future_small_head S hσ hfut F.t₁_pos
  obtain ⟨h0D, -, -, -⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hfull : Icc 0 b ⊆ I := F.nullFrame.geod.2.1.Icc_subset h0D hbD
  have hcont₁ : ContinuousOn γ (Icc τ F.t₁) := by
    intro t ht
    exact (F.nullFrame.geod.continuousAt S
      (hfull ⟨hτ.le.trans ht.1, ht.2.trans htb.le⟩)).continuousWithinAt
  have hcont₂ : ContinuousOn γ (Icc F.t₁ b) := by
    intro t ht
    exact (F.nullFrame.geod.continuousAt S
      (hfull ⟨F.t₁_pos.le.trans ht.1, ht.2⟩)).continuousWithinAt
  obtain ⟨N₁, p, e₁, hN₁, hp0, hp1, hpmono, hsrc₁⟩ :=
    c2_exists_strict_atlas_subdivision (E := E) (γ := γ) hτt hcont₁
  obtain ⟨N₂, q, e₂, hN₂, hq0, hq1, hqmono, hsrc₂⟩ :=
    c2_exists_strict_atlas_subdivision (E := E) (γ := γ) htb hcont₂
  let N := N₁ + 1 + N₂
  have hN : 0 < N := by dsimp only [N]; omega
  let T := c2ThreeBlockTime p q
  let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
  let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
    (radialFam S γ V₁) (radialFam S γ V₂) N₁
  let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ F.t₁)
  let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ F.t₁ b / b
  let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
  have hFamilies := c2_finite_canonical_families S hN₁ hN₂ σ ell u₀ w hσ F.nullFrame
    V₁ V₂ τ F.t₁ b hV₁ hV₂ (fun t ht => (hscreen t ht).1) (fun t ht => (hscreen t ht).2)
    hτ hτt htb hbD hV0 hV12 hV2b hsrc₀ hSI p q hpmono hqmono hp0 hp1 hq0 hq1
    e₁ e₂ hsrc₁ hsrc₂
  obtain ⟨havg, hν0, hνb, -, Le, νe, ρ, hProps⟩ := hFamilies
  let C : ℕ → ℝ → ℝ → X := fun i => chartCorr (e i) (R i) (νe i) (Le i)
  let velC : ℕ → ℝ → ℝ → E := fun i s t => c2ChartCorrVelocity (e i) (R i) (νe i) (Le i) (s, t)
  let κ : ℝ := -avg / 4
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hj : p (Fin.last N₁) = q 0 := hp1.trans hq0.symm
  have hend := c2ThreeBlockTime_endpoints p q hp0 hp1 hq0 hq1
  have hT0 : T 0 = 0 := hend.1
  have hTτ : T 1 = τ := hend.2.1
  have hTt : T (N₁ + 1) = F.t₁ := hend.2.2.1
  have hTN : T N = b := hend.2.2.2
  have hstep : ∀ i < N, T i < T (i + 1) :=
    c2ThreeBlockTime_strict_cells p q hpmono hqmono hj (by rw [hp0]; exact hτ)
  have hcell := c2ThreeBlockChart_actual_sources (γ := γ) hN₁ hN₂ p q hj
    (chartAt E (σ u₀)) e₁ e₂ (chart_mem_atlas E (σ u₀))
    (by simpa only [hp0] using hsrc₀) hsrc₁ hsrc₂
  have he : ∀ i < N, e i ∈ atlas E X := fun i hi => (hcell i hi).1
  have hsrc : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), γ t ∈ (e i).source :=
    fun i hi => (hcell i hi).2
  have hI : ∀ i < N, Icc (T i) (T (i + 1)) ⊆ I := by
    intro i hi t ht
    have hlo : 0 ≤ T i := by
      have h := (c2_nat_strict_grid_bounds (N := N) hstep i hi.le).1
      rw [hT0] at h
      exact h
    have hhi : T (i + 1) ≤ b := by
      have h := (c2_nat_strict_grid_bounds (N := N) hstep (i + 1) (by omega)).2
      rw [hTN] at h
      exact h
    exact hfull ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  have hLeq : ∀ i < N, EqOn (Le i) (rep (e i) γ F.n) (Icc (T i) (T (i + 1))) :=
    fun i hi => (hProps i hi).2.1
  have hνeq : ∀ i < N, EqOn (νe i) ν (Icc (T i) (T (i + 1))) :=
    fun i hi => (hProps i hi).2.2.2.1
  have hρpos : ∀ i < N, 0 < ρ i := fun i hi => (hProps i hi).2.2.2.2.1
  have hData (i : ℕ) (hi : i < N) := (hProps i hi).2.2.2.2.2
  have hbase : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), (R i) 0 =ᶠ[𝓝 t] γ :=
    fun i hi t ht => ((hData i hi).2.2.2.1 t ht).1
  have hcenter : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), C i 0 t = γ t :=
    fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.1
  have hrawcont : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)),
      ContinuousAt (fun z : ℝ × ℝ => R i z.1 z.2) (0, t) :=
    c2_actual_three_block_raw_continuous_base S (N₁ := N₁) (N₂ := N₂)
      σ ell u₀ w hσ V₁ V₂ τ hV₁ hV₂ hτ hτD hsrc₀ T hT0 hTτ hI
  obtain ⟨hHJ, hRJ, hRend, -, -, -⟩ := c2_actual_head_radial_junction_data
    S σ ell u₀ w hσ V₁ V₂ τ F.t₁ b hV₁ hV0 hτ hτD hsrc₀ hV12 hV2b
  have hrawjoin : ∀ i : ℕ, 0 < i → i < N → ∀ᶠ s in 𝓝 (0 : ℝ),
      R (i - 1) s (T i) = R i s (T i) :=
    c2ThreeBlockRaw_junctions (N₁ := N₁) (N₂ := N₂)
      (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) hN₁ T hTτ hTt
      (hHJ.mono (fun _ hs => hs.2)) hRJ
  have hΔ := c2_finite_corrected_mismatch_isLittleO (N := N) (γ := γ) (n := F.n)
    (ν := ν) (Le := Le) (νe := νe) (T := T) (e := e) (R := R)
    hstep he hsrc hLeq hνeq hbase hrawcont hrawjoin
  have hfuture := c2_finite_canonical_centers_future S hσ hfut
    (N := N) (T := T) (e := e) (R := R) (Le := Le) (νe := νe)
    hstep he hI hsrc (fun i hi => hbase i hi (T i) ⟨le_rfl, (hstep i hi).le⟩)
  obtain ⟨δG, hδG, hchron⟩ := c2Chron_of_finite_canonical_repairs S hN
    (C := C) (e := e) (T := T) (v := velC) (ρ := ρ) (γ := γ) (κ := κ)
    hκ hstep he hρpos
    (fun i hi => (hData i hi).1)
    (fun i hi => (hData i hi).2.1)
    (fun i hi => (hData i hi).2.2.1)
    (fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.2.2.1)
    (fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.2.2.2)
    hcenter
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.2.1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.2.2)
    hfuture hΔ
  have hNpred : N - 1 = N₁ + N₂ := by dsimp only [N]; omega
  have hlastRaw : ∀ s : ℝ, R (N - 1) s b = γ b := by
    intro s
    rw [hNpred]
    have hsel := (c2ThreeBlockRaw_first_last (N₁ := N₁) (N₂ := N₂)
      (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) hN₂).2
    change c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) N₁ (N₁ + N₂) s b = γ b
    rw [hsel]
    exact hRend s
  have hlast : ∀ s : ℝ, c2CanonicalCellNode C T s N = γ b :=
    c2_final_canonical_node_eq (γ := γ) (ν := ν) (Le := Le) (νe := νe)
      (R := R) (T := T) (e := e) hN hstep hTN hνb hsrc hνeq hlastRaw
  have h0N : (0 : ℕ) < N := hN
  have hstart : ∀ s : ℝ, |s| < ρ 0 → C 0 s 0 = σ (u₀ + s • w) :=
    (hData 0 h0N).2.2.2.2.2 rfl
  refine ⟨min δG (ρ 0), lt_min hδG (hρpos 0 h0N), fun s hs0 hs => ?_⟩
  have hc := hchron s hs0 (hs.trans_le (min_le_left _ _))
  have hfirst : c2CanonicalCellNode C T s 0 = σ (u₀ + s • w) := by
    change C 0 s (T 0) = σ (u₀ + s • w)
    rw [hT0]
    exact hstart s (hs.trans_le (min_le_right _ _))
  rw [hfirst, hlast s] at hc
  exact hc







end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.__p2m_sourceProof_f455201e28452501) := @SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.__p2m_sourceProof_f455201e28452501
