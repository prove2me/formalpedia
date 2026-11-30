-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.natCard_codeWordStages_finiteGroup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:26:38.557277+00:00
-- url     : https://prove2.me/submissions/e3a891cd-4337-44d4-923d-25617e58e257

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (N : NData D.R D.host D.what₂) : Nat.card (G0g N) = D.what₂.restRowsFiniteGroupCard := by
  unfold G0g
  rw [Nat.card_pi, Fintype.prod_sigma, N.restN_card_levelGroup_eq]
  refine Finset.prod_congr rfl fun k _ => ?_
  show ∏ _y : N.PlG k, Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) = _
  rw [Finset.prod_const, Finset.card_univ, N.card_PlG]
end Formalism.MainNotions.IntegralHeckeForms
