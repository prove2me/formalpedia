-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_B_third_bound_of_one_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:36.650403+00:00
-- url     : https://prove2.me/submissions/0d9f8a28-2a90-4562-8ec6-69542fe21fa7

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_44.hex_a6.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_weighted_bound_one_place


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
theorem _root_.solution {Aw Ch Cg CK : ℝ} {A : ℕ} (hCg : 2 ≤ Cg)
    (hO : BesselShellMomentBounds.OnePlace D Ch Cg 0
      (fun _ _ _ X => ∀ v, ThB.AllGaps (X.L v).lam (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) A CK 5
      (Aw * ((D.R.rS : ℝ) + 1) ^ 2)) : UniformConstantsAndStatements.TheoremBWeightedBound D Aw Ch Cg (CK + 6) :=
  BesselShellMomentBounds.theorem_B_weighted_bound_one_place hCg hO
end Formalism.MainNotions.BridgeLemma
