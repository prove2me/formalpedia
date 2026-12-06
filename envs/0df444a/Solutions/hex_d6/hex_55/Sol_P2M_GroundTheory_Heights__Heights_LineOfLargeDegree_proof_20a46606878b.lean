-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LineOfLargeDegree_proof_20a46606878b
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:48.961638+00:00
-- url     : https://prove2.me/submissions/01a86391-451d-4a5b-bfc4-122f076d8063

import Mathlib
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_be.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_OfMoriwakiHS
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_38.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PLineOfLargeDegreeX
import Theorems.hex_ba.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_full_48661722fa03
import Theorems.hex_68.hex_80.Thm_P2M_GroundTheory_Heights__Heights_LineOfLargeDegreeFromZ_ofOpen_16daa9c9e2b8
import Theorems.hex_44.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Z1_proof_96283c8619a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo
theorem solution (hM : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement) (hZ2 : SuccessiveMinimaUpperBound)
    (hI : ReciprocityTheory.ChartRestriction.G.AI.I2.ExistsStatement)
    (hVI : VertRIndex.Statement) (hSN : SectionIndexNorm.Statement)
    (hEnergy : DualMetricEnergy.Statement)
    (hBasis : DualTopBasisChange.Statement) (hStacked : DualTopStacked.Statement)
    (hSDeg : DualStackedDegree.Statement) (hBC : DualStdBaseChange.Statement)
    (hGL : GrassLinesProj.Statement) (hCharts : DualGeomDegCharts.Statement)
    (hGChart : GrassGeomDegChart.Statement) (hMass : ChartMassInvariant.Statement)
    (hDeg : DegreeStatement) (hInd : PtsIndepStatement) :
    LineOfLargeDegree.Statement := by
  exact LineOfLargeDegreeFromZ.ofOpen hVI hSN hEnergy hBasis hStacked hSDeg hBC hGL hCharts hGChart hMass
    hDeg hInd (LowerBoundFree.Z1.proof hM HilbertSamuel.BirationalModelExists.full) hZ2 hI
