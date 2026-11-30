-- Prove2me | Theorems.hex_29.hex_b8.Thm_GlobalTheory_TensHead_exists_maximal_stab_of_finset
-- name    : GlobalTheory.TensHead.exists_maximal_stab_of_finset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:01:58.816643+00:00
-- url     : https://prove2.me/theorems/29b8afc9-92f3-411f-968b-d8b43207869c
-- title:
--   Tens Head: exists maximal stab of finset
-- statement:
--   The Tens Head construction uses the exists maximal stab of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMaximalOperatorStableOfFinsetGenerating.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMaximalOperatorStableOfFinsetGenerating.lean#L7-L34

import Definitions.hex_30.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleOver
import Definitions.hex_4d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMaximalOperatorStableOfFinsetGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.TensHead

theorem GlobalTheory.TensHead.exists_maximal_stab_of_finset {V : Type} [AddCommGroup V] [Module ℂ V]
    (G : Set (Module.End ℂ V)) (R : Submodule ℂ V) (F : Finset V)
    (hF : ∀ N : Submodule ℂ V, R ≤ N → Stab G N → (↑F : Set V) ⊆ ↑N → N = ⊤) :
    ∀ N : Submodule ℂ V, R ≤ N → Stab G N → N ≠ ⊤ →
      ∃ N' : Submodule ℂ V, N ≤ N' ∧ Stab G N' ∧ N' ≠ ⊤ ∧
        ∀ U : Submodule ℂ V, Stab G U → N' ≤ U → U = N' ∨ U = ⊤ := by sorry
