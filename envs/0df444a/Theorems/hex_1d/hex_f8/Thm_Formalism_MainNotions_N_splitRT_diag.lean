-- Prove2me | Theorems.hex_1d.hex_f8.Thm_Formalism_MainNotions_N_splitRT_diag
-- name    : Formalism.MainNotions.N.splitRT_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:39:06.591445+00:00
-- url     : https://prove2.me/theorems/1df850b5-576f-455a-ace1-edfa2673fe66
-- title:
--   N: split RT diag
-- statement:
--   The N construction uses the split RT diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L18-L24

import Mathlib
import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Matrix

theorem Formalism.MainNotions.N.splitRT_diag (Kf : Type) [Field Kf] (r t : ℕ) (c : Kf) (z : Fin (r + t) → Kf) :
    splitRT Kf r t ((Matrix.diagonal (fun k : Fin (r + t) => if (k : ℕ) < r then 1 else c)).mulVec z) =
      ((splitRT Kf r t z).1, c • (splitRT Kf r t z).2) := by sorry
