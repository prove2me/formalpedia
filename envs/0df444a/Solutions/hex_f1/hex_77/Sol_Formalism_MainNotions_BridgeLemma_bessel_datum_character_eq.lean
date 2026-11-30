-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.bessel_datum_character_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:33.685597+00:00
-- url     : https://prove2.me/submissions/4c1a7649-b7f0-49cc-9cf5-0d57afb85a1a

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit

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
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Ch Cg : ℝ} {T T' : ℕ} {b dist : ℝ} (X : ThB.BData D Ch Cg T T' b dist) (v : D.what₂.Tau) :
    (X.L v).c = cOfDpsi ((Bridge.kaS D : ℝ) : ℂ) := (X.hL v).2.2.1
end Formalism.MainNotions.BridgeLemma
