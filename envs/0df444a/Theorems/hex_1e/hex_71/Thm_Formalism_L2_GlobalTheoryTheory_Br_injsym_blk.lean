-- Prove2me | Theorems.hex_1e.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_Br_injsym_blk
-- name    : Formalism.L2.GlobalTheoryTheory.Br.injsym_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:56:33.029046+00:00
-- url     : https://prove2.me/theorems/1e71f84c-6e12-51e4-954c-94e98b7ec4ac
-- title:
--   Br: injsym blk
-- statement:
--   The Br construction uses the injsym blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L97-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L97-L125

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {K : Type} {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.injsym_blk [Field K] {N k rS t : ℕ} (hN : n + 1 = N) (hr : rSym k rS ≤ n) (M : Matrix (Fin n) (Fin n) K)
    (h : InJSym k rS t false M) : InJSym k rS t true (blkDg hN M) := by sorry
