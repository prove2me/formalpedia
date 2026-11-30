-- Prove2me | Theorems.hex_10.hex_54.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_nonW_image
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_nonW_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:10.694147+00:00
-- url     : https://prove2.me/theorems/1054ce9c-552b-5ad8-9c74-f34930998fa3
-- title:
--   symbol Generator Data: dv non W image
-- statement:
--   The symbol Generator Data construction uses the dv non W image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L362-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L362-L374

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_nonW_image (j : ℤ) :
    nonW F j = (univ.filter fun i : Fin (Mj F j) => ¬ F.IsW j (eL F j i)).image (eL F j) := by sorry
