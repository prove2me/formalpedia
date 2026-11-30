-- Prove2me | Theorems.hex_1c.hex_ac.Thm_UpperTheory_V_ConeExtensionAcyclic_bd_mem
-- name    : UpperTheory.V.ConeExtensionAcyclic.bd_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:18:57.327145+00:00
-- url     : https://prove2.me/theorems/1cacfbaf-681c-45b3-aee5-470e46ad49c8
-- title:
--   Cone Extension Acyclic: bd mem
-- statement:
--   The Cone Extension Acyclic construction uses the bd mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/BdMem.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/BdMem.lean#L5-L11

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_56.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_BdMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.bd_mem :
    ∀ {I : Type} {S : ∀ n, Set (Fin n → I)}, FaceClosed S → ∀ (n : ℕ) (c : Ch I (n + 1)), c ∈ Finsupp.supported ℤ ℤ (S (n + 1)) → bd I n c ∈ Finsupp.supported ℤ ℤ (S n) := by sorry
