-- Prove2me | Theorems.hex_3d.hex_9e.Thm_Formalism_HadamardInequality_P_epow_succ_right
-- name    : Formalism.HadamardInequality.P.epow_succ_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:58:51.586685+00:00
-- url     : https://prove2.me/theorems/3d9e347a-e4e7-5ea0-b865-db7dd5d4232e
-- title:
--   P: epow succ right
-- statement:
--   The P construction uses the epow succ right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GelfandTransference/HadamardGelfand/Highest.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GelfandTransference/HadamardGelfand/Highest.lean#L14-L29

import Mathlib
import Definitions.hex_6a.hex_19.Def_Formalism_GelfandTransference_Statement
import Definitions.hex_9c.hex_d8.Def_Formalism_GelfandTransference_GelfandCentral
import Definitions.hex_d8.hex_4a.Def_Formalism_GelfandTransference_HadamardGelfand_Gelfand
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.HadamardInequality Formalism.HadamardInequality.P
variable {A : Type} [Ring A] {n : ℕ}

theorem Formalism.HadamardInequality.P.epow_succ_right (E : Fin n → Fin n → A) :
    ∀ (k : ℕ) (a b : Fin n), epow E (k + 1) a b = ∑ c, epow E k a c * E c b := by sorry
