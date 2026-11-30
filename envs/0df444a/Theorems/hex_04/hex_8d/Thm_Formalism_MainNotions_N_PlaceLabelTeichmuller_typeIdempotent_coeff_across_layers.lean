-- Prove2me | Theorems.hex_04.hex_8d.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_typeIdempotent_coeff_across_layers
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.typeIdempotent_coeff_across_layers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:06:03.549024+00:00
-- url     : https://prove2.me/theorems/048d3a27-db54-540b-8828-7de425178b27
-- title:
--   Place Label Teichmuller: type Idempotent coeff across layers
-- statement:
--   The Place Label Teichmuller construction uses the type Idempotent coeff across layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L464-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L464-L471

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG
variable [DecidableEq (Σ k : Fin 2, D.nd.PlG k)]
open Classical

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.typeIdempotent_coeff_across_layers (g : G0g D.nd) :
    D.ntypes.e0.coeff g = ∑ p : (∀ kv : (Σ k : Fin 2, D.nd.PlG k), Fin D.R.r → ZMod (D.host.g kv.1)),
      if goodVec D p then ∏ kv, (ESer D kv (p kv)).coeff (g kv) else 0 := by sorry
