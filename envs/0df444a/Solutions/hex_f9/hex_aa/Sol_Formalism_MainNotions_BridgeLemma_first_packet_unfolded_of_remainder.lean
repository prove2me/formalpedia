-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.first_packet_unfolded_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:42.623472+00:00
-- url     : https://prove2.me/submissions/c5d508e6-0ce7-4c29-a21d-c172c0af34fc

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_a6.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_first_packet_unfolded_of_nongeneric_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps) (g : UniformConstantsAndStatements.Given)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (a : UniformConstantsAndStatements.AdmC) {c C : ℝ} (hc : c < a.cL) (hR : FirstPacketRemainder Fm g a C) :
    UniformConstantsAndStatements.FirstFiltrationHypotheses Fm g a → UniformConstantsAndStatements.ConclusionF1 Fm g c (C + 1) :=
  fun hA => first_packet_unfolded_of_nongeneric_unit Fm g a hc (hR hA) hA
end Formalism.MainNotions.BridgeLemma
