-- Prove2me | Theorems.hex_20.hex_ca.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub_Pg
-- name    : Formalism.MainNotions.BridgeCSB.Fil.sub_Pg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:58.548153+00:00
-- url     : https://prove2.me/theorems/20ca37ce-5745-5abf-8d6b-a0efe8b96194
-- title:
--   Fil: sub Pg
-- statement:
--   The Fil construction uses the sub Pg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L703-L709
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L703-L709

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}

theorem Formalism.MainNotions.BridgeCSB.Fil.sub_Pg {p : ℕ} {M : Mat k r} (h : Fil p M) : Fil (p + 1) (M - _root_.Formalism.MainNotions.BridgeCSB.Pg p M) := by sorry
