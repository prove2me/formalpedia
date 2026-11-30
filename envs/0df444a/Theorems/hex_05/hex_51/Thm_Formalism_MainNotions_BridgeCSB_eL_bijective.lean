-- Prove2me | Theorems.hex_05.hex_51.Thm_Formalism_MainNotions_BridgeCSB_eL_bijective
-- name    : Formalism.MainNotions.BridgeCSB.eL_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:53:07.070637+00:00
-- url     : https://prove2.me/theorems/0551e2fa-725a-564a-ac4c-37b23bbe537a
-- title:
--   Bridge CSB: e L bijective
-- statement:
--   The Bridge CSB construction uses the e L bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1160-L1169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1160-L1169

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
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure

theorem Formalism.MainNotions.BridgeCSB.eL_bijective : Function.Bijective (eL (k := k) (r := r)) := by sorry
