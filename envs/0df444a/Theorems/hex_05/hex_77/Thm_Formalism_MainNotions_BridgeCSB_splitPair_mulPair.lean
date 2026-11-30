-- Prove2me | Theorems.hex_05.hex_77.Thm_Formalism_MainNotions_BridgeCSB_splitPair_mulPair
-- name    : Formalism.MainNotions.BridgeCSB.splitPair_mulPair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:53:12.139318+00:00
-- url     : https://prove2.me/theorems/05777ae5-ca2c-54dd-b150-f1036e067971
-- title:
--   Bridge CSB: split Pair mul Pair
-- statement:
--   The Bridge CSB construction uses the split Pair mul Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L112-L121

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
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}

theorem Formalism.MainNotions.BridgeCSB.splitPair_mulPair {z : Fin (2 * r + k + 1) → ℂ} {p : Mt k r × Mt k r} (h1 : Matrix.of p.1 ∈ UWset k r z)
    (h2 : Matrix.of p.2 ∈ Nset k r) : splitP (mulP p) = p := by sorry
