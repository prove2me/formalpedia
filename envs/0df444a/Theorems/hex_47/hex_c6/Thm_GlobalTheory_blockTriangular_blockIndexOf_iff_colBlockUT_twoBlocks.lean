-- Prove2me | Theorems.hex_47.hex_c6.Thm_GlobalTheory_blockTriangular_blockIndexOf_iff_colBlockUT_twoBlocks
-- name    : GlobalTheory.blockTriangular_blockIndexOf_iff_colBlockUT_twoBlocks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:49:24.91645+00:00
-- url     : https://prove2.me/theorems/47c63e66-5a56-53f6-b7b4-ffac128124cb
-- title:
--   Global Theory: block Triangular block Index Of iff col Block UT two Blocks
-- statement:
--   The Global Theory construction uses the block Triangular block Index Of iff col Block UT two Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockTriangularBlockIndexOfIffColBlockUTTwoBlock.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockTriangularBlockIndexOfIffColBlockUTTwoBlock.lean#L21-L29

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

theorem GlobalTheory.blockTriangular_blockIndexOf_iff_colBlockUT_twoBlocks :
    ∀ {κ : Type} [CommRing κ] {n r t : ℕ}, n = r + t → ∀ g : GL (Fin n) κ,
      (g ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf r t) ↔ g ∈ Formalism.L2.Col.blockUT n κ r [t]) ∧
        (g ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r) ↔ g ∈ Formalism.L2.Col.blockUT n κ r [t]) := by sorry
