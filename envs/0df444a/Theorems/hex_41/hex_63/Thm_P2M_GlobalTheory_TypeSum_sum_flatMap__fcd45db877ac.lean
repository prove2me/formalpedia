-- Prove2me | Theorems.hex_41.hex_63.Thm_P2M_GlobalTheory_TypeSum_sum_flatMap__fcd45db877ac
-- name    : P2M_GlobalTheory_TypeSum_sum_flatMap__fcd45db877ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:49.576866+00:00
-- url     : https://prove2.me/theorems/4163c708-4620-5c7f-9fde-92894950644e
-- title:
--   P2 M Global Theory Type Sum sum flat Map  fcd45db877ac: P2 M Global Theory Type Sum sum flat Map  fcd45db877ac
-- statement:
--   The P2 M Global Theory Type Sum sum flat Map  fcd45db877ac construction uses the P2 M Global Theory Type Sum sum flat Map  fcd45db877ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CaspowExpand.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CaspowExpand.lean#L46-L50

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

theorem P2M_GlobalTheory_TypeSum_sum_flatMap__fcd45db877ac {α M : Type} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by sorry

alias «GlobalTheory».«TypeSum».«sum_flatMap'» := P2M_GlobalTheory_TypeSum_sum_flatMap__fcd45db877ac
