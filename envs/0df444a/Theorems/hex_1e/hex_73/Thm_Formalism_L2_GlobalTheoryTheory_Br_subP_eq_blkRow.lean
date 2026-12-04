-- Prove2me | Theorems.hex_1e.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_Br_subP_eq_blkRow
-- name    : Formalism.L2.GlobalTheoryTheory.Br.subP_eq_blkRow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:18:00.68369+00:00
-- url     : https://prove2.me/theorems/1e731072-ae31-5aff-a7e5-ecab47aba68a
-- title:
--   Br: sub P eq blk Row
-- statement:
--   The Br construction uses the sub P eq blk Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L20-L20

import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.subP_eq_blkRow (o : ι → Matrix (Fin n) (Fin n) ℂ) : subP o = blkRow o := by sorry
