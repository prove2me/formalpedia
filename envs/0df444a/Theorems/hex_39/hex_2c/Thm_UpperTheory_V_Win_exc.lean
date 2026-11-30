-- Prove2me | Theorems.hex_39.hex_2c.Thm_UpperTheory_V_Win_exc
-- name    : UpperTheory.V.Win.exc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:41:56.003991+00:00
-- url     : https://prove2.me/theorems/392c3346-19d3-5fbc-a5f5-b155d17d470e
-- title:
--   Win: exc
-- statement:
--   The Win construction uses the exc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Exc.lean#L7-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Exc.lean#L7-L42

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_f7.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Near1
import Definitions.hex_aa.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Exc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.exc :
    ∀ (l R : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀], ABound l R L₀ →
      ∃ c : ℕ, (∃ ζ : L₀, IsPrimitiveRoot ζ (l ^ c)) ∧ ∀ Z : ℕ, ∃ Exc : Finset ℕ, FirstBound l R c L₀ Z Exc := by sorry
