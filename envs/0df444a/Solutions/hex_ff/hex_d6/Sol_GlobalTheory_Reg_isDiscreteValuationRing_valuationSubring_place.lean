-- Prove2me | solution 1 for GlobalTheory.Reg.isDiscreteValuationRing_valuationSubring_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:50:42.157127+00:00
-- url     : https://prove2.me/submissions/8dcafc90-7ea4-4260-9558-d515af90e306

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_90.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteIntegralChartCoverFlagSpaceStatement
import Definitions.hex_76.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRefinedCoveringChartFamilyStatement
import Definitions.hex_39.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringChartsStatement
import Definitions.hex_91.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsEveryFinitePlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg
namespace GlobalTheory.Reg
theorem _root_.solution {K : Type} [Field K] [NumberField K]
    (la : HeightOneSpectrum (𝓞 K)) : IsDiscreteValuationRing (la.valuation K).valuationSubring :=
  (la.valuation K).valuationSubring_isDiscreteValuationRing
end GlobalTheory.Reg
