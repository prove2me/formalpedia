-- Prove2me | Theorems.hex_43.hex_90.Thm_UpperTheory_V_Win_rootdeg
-- name    : UpperTheory.V.Win.rootdeg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:32:29.25547+00:00
-- url     : https://prove2.me/theorems/43909e08-6d5d-5ce2-b836-a813cf5568bb
-- title:
--   Win: rootdeg
-- statement:
--   The Win construction uses the rootdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Rootdeg.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Rootdeg.lean#L6-L26

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Rootdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.rootdeg :
    ∀ (L : Type) [Field L] [NumberField L] (l k : ℕ), l.Prime → (∃ ζ : L, IsPrimitiveRoot ζ (l ^ k)) →
      l ^ k ≤ 2 * Module.finrank ℚ L := by sorry
