-- Prove2me | Theorems.hex_07.hex_81.Thm_GlobalTheory_Dec_diag_ne_zero_of_posDef_mul_conjTranspose
-- name    : GlobalTheory.Dec.diag_ne_zero_of_posDef_mul_conjTranspose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:44:03.310376+00:00
-- url     : https://prove2.me/theorems/07816328-477e-52ad-aa99-3e814c63f598
-- title:
--   Dec: diag ne zero of pos Def mul conj Transpose
-- statement:
--   The Dec construction uses the diag ne zero of pos Def mul conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiPositiveDefiniteCholeskyFormula.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiPositiveDefiniteCholeskyFormula.lean#L57-L63

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_50.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiPositiveDefiniteCholeskyFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.diag_ne_zero_of_posDef_mul_conjTranspose {n : ℕ} {b : Matrix (Fin n) (Fin n) ℂ} (hb : IsLo b)
    (hx : (b * bᴴ).PosDef) (l : Fin n) : b l l ≠ 0 := by sorry
