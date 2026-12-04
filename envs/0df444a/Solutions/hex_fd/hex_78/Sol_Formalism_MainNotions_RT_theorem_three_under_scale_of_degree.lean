-- Prove2me | solution 1 for Formalism.MainNotions.RT.theorem_three_under_scale_of_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:36.144275+00:00
-- url     : https://prove2.me/submissions/d3de47a1-8652-4976-aff5-d56fc1c07d37

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Theorems.hex_8f.hex_b5.Thm_Formalism_MainNotions_RT_theorem_three_explicit_iff_scale
import Theorems.hex_ee.hex_f2.Thm_Formalism_MainNotions_RT_theorem_three_at_scale_of_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S MeasureTheory Matrix
namespace Formalism.MainNotions.RT
theorem _root_.solution (D : D7) (hHC : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.HCFormalDegree D) (hW : DiscreteSeriesWeylDimension.WeylForK)
    (hL : DiscreteSeriesWeylDimension.LowKMultOne) : DiscreteSeriesDegreeBoundsOfScaleAgreement D := fun hT => (theorem_three_explicit_iff_scale D).mpr (theorem_three_at_scale_of_degree D.s.cdScale (hHC hT) hW hL)
end Formalism.MainNotions.RT
