-- Prove2me | Theorems.hex_23.hex_88.Thm_GlobalTheory_GoodCharsCompare_exists_block
-- name    : GlobalTheory.GoodCharsCompare.exists_block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:02.266195+00:00
-- url     : https://prove2.me/theorems/23889fe1-f68c-5f1e-a5d1-bdc22c8edfa1
-- title:
--   Good Chars Compare: exists block
-- statement:
--   The Good Chars Compare construction uses the exists block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L380-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L380-L411

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.exists_block {r : ℕ} (b : Fin r → ℕ) (y : ℕ → Fbar g)
    (hy : ∀ c ∈ Finset.univ.image b, y c ^ (g ^ Fintype.card {a : Fin r // b a = c} - 1) = 1) :
    ∃ p : blockTri (κ := ZMod g) b, ∀ c ∈ Finset.univ.image b,
      minpoly (ZMod g) (blkMat b c p) = minpoly (ZMod g) (y c) := by sorry
