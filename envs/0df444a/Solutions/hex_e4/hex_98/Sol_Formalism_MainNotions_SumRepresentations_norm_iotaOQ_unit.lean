-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.norm_iotaOQ_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:54:09.405061+00:00
-- url     : https://prove2.me/submissions/7694c75e-d2dc-4805-b37c-b2bdb0649ba1

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_2c.hex_ea.Thm_Formalism_MainNotions_SumRepresentations_norm_iotaOQ_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (u : (N.O i)ˣ) : ‖iotaOQ N A i (u : N.O i)‖ = 1 := by
  refine le_antisymm (norm_iotaOQ_le_one N A i _) ?_
  have h1 : ‖iotaOQ N A i (u : N.O i)‖ * ‖iotaOQ N A i ((u⁻¹ : (N.O i)ˣ) : N.O i)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have h2 := norm_iotaOQ_le_one N A i ((u⁻¹ : (N.O i)ˣ) : N.O i)
  nlinarith [norm_nonneg (iotaOQ N A i (u : N.O i))]
end Formalism.MainNotions.SumRepresentations
