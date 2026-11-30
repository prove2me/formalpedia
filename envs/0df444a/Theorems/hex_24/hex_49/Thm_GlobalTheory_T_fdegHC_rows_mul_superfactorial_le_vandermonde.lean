-- Prove2me | Theorems.hex_24.hex_49.Thm_GlobalTheory_T_fdegHC_rows_mul_superfactorial_le_vandermonde
-- name    : GlobalTheory.T.fdegHC_rows_mul_superfactorial_le_vandermonde
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:06:55.760944+00:00
-- url     : https://prove2.me/theorems/2449cc60-2d53-5e6a-90ee-3ddb4c0d5fc1
-- title:
--   T: fdeg HC rows mul superfactorial le vandermonde
-- statement:
--   The T construction uses the fdeg HC rows mul superfactorial le vandermonde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermondeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermondeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermonde
import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermondeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fdegHC_rows_mul_superfactorial_le_vandermonde : ∀ (R : Ranks) (P Q : HCParam R), Q.v = P.v → Q.b = P.b → ∀ B : ℝ, 1 ≤ B → (∀ i j, ((P.v i : ℚ) : ℝ) + ((P.b j : ℚ) : ℝ) ≤ B) → (∀ j j', ((P.b j' : ℚ) : ℝ) - ((P.b j : ℚ) : ℝ) ≤ B) → Formalism.QuantumDeterminants.fdegHC (Formalism.MainNotions.S.lamSH R P) * Formalism.MainNotions.StandardLattice.facProd R.r ≤ B ^ ((R.k - 1) * R.m + R.m * (R.m - 1) / 2) * Formalism.MainNotions.StandardLattice.vand (fun i => ((Q.u i : ℚ) : ℝ)) := by sorry
