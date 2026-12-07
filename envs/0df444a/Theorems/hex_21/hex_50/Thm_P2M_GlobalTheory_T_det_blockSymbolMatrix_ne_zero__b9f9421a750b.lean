-- Prove2me | Theorems.hex_21.hex_50.Thm_P2M_GlobalTheory_T_det_blockSymbolMatrix_ne_zero__b9f9421a750b
-- name    : P2M_GlobalTheory_T_det_blockSymbolMatrix_ne_zero__b9f9421a750b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:55:38.371239+00:00
-- url     : https://prove2.me/theorems/2150290d-4b98-507e-a912-e09df9374287
-- title:
--   P2 M Global Theory T det block Symbol Matrix ne zero  b9f9421a750b: P2 M Global Theory T det block Symbol Matrix ne zero  b9f9421a750b
-- statement:
--   The P2 M Global Theory T det block Symbol Matrix ne zero  b9f9421a750b construction uses the P2 M Global Theory T det block Symbol Matrix ne zero  b9f9421a750b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetBlockSymbolMatrixNeZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetBlockSymbolMatrixNeZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockSymbolMatrixNeZero
import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockSymbolMatrixNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_det_blockSymbolMatrix_ne_zero__b9f9421a750b : ∀ (E : Type) [Field E] (J : Type) [Fintype J] [DecidableEq J] (δ e : ℕ) (g : Fin δ → E) (R : Matrix (Fin δ) (Fin δ) E), (∀ p, g p ≠ 0) → R.det ≠ 0 → (Matrix.of fun i i' : J × Fin δ => if i.1 = i'.1 then g i.2 ^ e * R i.2 i'.2 else 0).det ≠ 0 := by sorry

alias «GlobalTheory».«T».«det_blockSymbolMatrix_ne_zero'» := P2M_GlobalTheory_T_det_blockSymbolMatrix_ne_zero__b9f9421a750b
