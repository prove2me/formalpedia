-- Prove2me | solution 1 for Formalism.DimensionVariation.perEmbedding6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T16:27:25.062561+00:00
-- url     : https://prove2.me/submissions/aad2a282-f2d5-4669-9a2a-e4f224e8668b

import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_77.hex_2a.Def_Formalism_ThetaSupremumBounds_FinalJ
import Definitions.hex_58.hex_22.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_GlobalBoundRefinements
import Definitions.hex_4e.hex_3c.Def_Formalism_ThetaSupremumBounds_DivIneqRecordTwoConst6
import Theorems.hex_90.hex_f1.Thm_Formalism_DimensionVariation_per_embedding_explicit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped Real
open Formalism Formalism.DimensionVariation
open Formalism.LatticeIndexTer (ph)
namespace Formalism.DimensionVariation
theorem _root_.solution : PerEmbedding6 := per_embedding_explicit
end Formalism.DimensionVariation
