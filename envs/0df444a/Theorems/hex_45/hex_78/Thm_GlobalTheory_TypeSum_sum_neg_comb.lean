-- Prove2me | Theorems.hex_45.hex_78.Thm_GlobalTheory_TypeSum_sum_neg_comb
-- name    : GlobalTheory.TypeSum.sum_neg_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:47:36.853277+00:00
-- url     : https://prove2.me/theorems/4578c81f-7488-588b-8ddf-f28f0a74398b
-- title:
--   Type Sum: sum neg comb
-- statement:
--   The Type Sum construction uses the sum neg comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CaspowExpand.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CaspowExpand.lean#L34-L40

import Mathlib
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
import Definitions.hex_30.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CaspowExpand
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.TypeSum
open GlobalTheory.LowTypeDetermined
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.sum_neg_comb (L : List (ℂ × List (Mx n))) (f : List (Mx n) → H) :
    (L.map fun u => (-u.1) • f u.2).sum = -(L.map fun u => u.1 • f u.2).sum := by sorry
