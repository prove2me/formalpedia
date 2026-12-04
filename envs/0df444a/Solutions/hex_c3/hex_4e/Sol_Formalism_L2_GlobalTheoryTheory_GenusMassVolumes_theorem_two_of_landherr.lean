-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.theorem_two_of_landherr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:35.395599+00:00
-- url     : https://prove2.me/submissions/f6a1a203-8a86-4c80-93ed-d419d6f86d0d

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Theorems.hex_13.hex_dd.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volRatioTrue_of_named
import Theorems.hex_97.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_theorem_two_of_volume_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hT : VolTie D) (hI : VolSigIndep D) (hL : LandherrSig D)
    (hC : ∀ n, 2 ≤ n → ClassItemsAt D n) : Conclusion2 D :=
  theorem_two_of_volume_ratio D (volRatioTrue_of_named D hT hI hL hC) hT
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
