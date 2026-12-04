-- Prove2me | Theorems.hex_03.hex_7b.Thm_GlobalTheory_blockIndexOf_blockIndexTwo_eq_coarseBlocks_pointwise
-- name    : GlobalTheory.blockIndexOf_blockIndexTwo_eq_coarseBlocks_pointwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:08:14.999497+00:00
-- url     : https://prove2.me/theorems/037b2c2f-5c01-4182-a03c-c1f96ec95016
-- title:
--   Global Theory: block Index Of block Index Two eq coarse Blocks pointwise
-- statement:
--   The Global Theory construction uses the block Index Of block Index Two eq coarse Blocks pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockTriangularBlockIndexOfIffColBlockUTTwoBlock.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockTriangularBlockIndexOfIffColBlockUTTwoBlock.lean#L8-L19

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.blockIndexOf_blockIndexTwo_eq_coarseBlocks_pointwise {n r t : ℕ} (hn : n = r + t) (a : Fin n) :
    Formalism.L2.DIV.blkOf r t a = Formalism.L2.Col.coarse r [t] a.val ∧
      Formalism.L2.DIV.blk2 r a = Formalism.L2.Col.coarse r [t] a.val := by sorry
