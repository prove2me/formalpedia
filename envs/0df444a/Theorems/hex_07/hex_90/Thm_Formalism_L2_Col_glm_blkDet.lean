-- Prove2me | Theorems.hex_07.hex_90.Thm_Formalism_L2_Col_glm_blkDet
-- name    : Formalism.L2.Col.glm_blkDet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:56:21.487521+00:00
-- url     : https://prove2.me/theorems/079010a5-95d0-4b65-b854-adbb8d4f1511
-- title:
--   Col: glm blk Det
-- statement:
--   The Col construction uses the glm blk Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L202-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L202-L214

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Forms (blkOf entN InJ blkMat)
variable {κ k' K : Type} [CommRing κ] [Field k'] [Field K] {n : ℕ}

theorem Formalism.L2.Col.glm_blkDet (e : κ ≃+* k') {a t j s : ℕ} (ht : 0 < t) (hs : s < j) (hn : a + j * t ≤ n)
    (M : ↥(blockUT n κ a (List.replicate j t))) :
    e ((blkDet n κ (coarse a (List.replicate j t)) (s + 1) M : κˣ) : κ) =
      (blkMat a t s ((M.1 : Matrix (Fin n) (Fin n) κ).map e)).det := by sorry
