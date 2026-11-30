-- Prove2me | Theorems.hex_48.hex_bf.Thm_UpperTheory_exists_eigenvector_of_root
-- name    : UpperTheory.exists_eigenvector_of_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:05.733684+00:00
-- url     : https://prove2.me/theorems/48bfdfd9-b69d-5a48-b69a-3be921e6a6b6
-- title:
--   Upper Theory: exists eigenvector of root
-- statement:
--   The Upper Theory construction uses the exists eigenvector of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsEigenvectorOfRoot.lean#L4-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsEigenvectorOfRoot.lean#L4-L43

import Mathlib
import Definitions.hex_03.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsEigenvectorOfRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.exists_eigenvector_of_root :
    ∀ {L C D W : Type} [Field L] [Field C] [AddCommGroup D] [Module L D] [FiniteDimensional L D] [AddCommGroup W] [Module C W] [FiniteDimensional C W] (s : L →+* C) (j : D →+ W) (S : Module.End L D) (T : Module.End C W), (∀ (a : L) (x : D), j (a • x) = s a • j x) → Submodule.span C (Set.range j) = ⊤ → (∀ x, T (j x) = j (S x)) → ∀ (q : L[X]) (b : C), b ∈ T.charpoly.roots → q.eval₂ s b = 0 → ∃ x : D, x ≠ 0 ∧ aeval S q x = 0 := by sorry
