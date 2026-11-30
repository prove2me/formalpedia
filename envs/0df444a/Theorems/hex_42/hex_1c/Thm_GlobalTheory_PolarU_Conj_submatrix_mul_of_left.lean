-- Prove2me | Theorems.hex_42.hex_1c.Thm_GlobalTheory_PolarU_Conj_submatrix_mul_of_left
-- name    : GlobalTheory.PolarU.Conj.submatrix_mul_of_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:34.752192+00:00
-- url     : https://prove2.me/theorems/421c5427-a833-5589-b0b7-e93f085f64e9
-- title:
--   Conj: submatrix mul of left
-- statement:
--   The Conj construction uses the submatrix mul of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L37-L49

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker

theorem GlobalTheory.PolarU.Conj.submatrix_mul_of_left {n : Type} [Fintype n] (P : n → Prop) [DecidablePred P]
    (A S : Matrix n n ℂ) (hA : ∀ i j, P i → ¬ P j → A i j = 0) :
    (A * S).submatrix (Subtype.val : {i // P i} → n) (Subtype.val : {i // P i} → n) =
      A.submatrix Subtype.val (Subtype.val : {i // P i} → n) *
        S.submatrix Subtype.val Subtype.val := by sorry
