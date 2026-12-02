-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.length_quot_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:36.180236+00:00
-- url     : https://prove2.me/submissions/f6afedc6-6f4a-48db-a923-6167a29487e4

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_8c.hex_45.Thm_Formalism_NG_IdempotentNormalFormsLenFacts_length_quot_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (a : O)
    (ha : a ≠ 0) : Module.length O (O ⧸ Ideal.span {a}) ≠ ⊤ := by
  rw [Formalism.NG.IdempotentNormalFormsLenFacts.length_quot_span]
  exact fun h => ha (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
end Formalism.MainNotions.EmbeddingTypes
