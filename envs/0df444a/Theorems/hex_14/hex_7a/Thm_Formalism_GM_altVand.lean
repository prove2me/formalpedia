-- Prove2me | Theorems.hex_14.hex_7a.Thm_Formalism_GM_altVand
-- name    : Formalism.GM.altVand
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:22:01.951882+00:00
-- url     : https://prove2.me/theorems/147a4e89-28ed-4fe9-89f1-d8f6fcc91a9d
-- title:
--   GM: alt Vand
-- statement:
--   The GM construction uses the alt Vand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/LevelSum.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/LevelSum.lean#L7-L49

import Definitions.hex_bb.hex_9a.Def_Formalism_MahlerMeasure_LevelSum
import Definitions.hex_16.hex_92.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM
open Finset

theorem Formalism.GM.altVand (B : ℕ) : ∀ z l : ℕ,
    ∑ j ∈ range (l + 1), (-1 : ℚ) ^ j * (B.choose j : ℚ) * ((z + B + (l - j)).choose (l - j) : ℚ)
      = ((z + l).choose l : ℚ) := by sorry
