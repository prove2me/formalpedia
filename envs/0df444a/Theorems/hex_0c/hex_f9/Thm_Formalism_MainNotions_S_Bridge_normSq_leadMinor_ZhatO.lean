-- Prove2me | Theorems.hex_0c.hex_f9.Thm_Formalism_MainNotions_S_Bridge_normSq_leadMinor_ZhatO
-- name    : Formalism.MainNotions.S.Bridge.normSq_leadMinor_ZhatO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:18:57.024711+00:00
-- url     : https://prove2.me/theorems/0cf9f1a2-a983-5ff4-b6a1-91ef58d0775c
-- title:
--   Bridge: norm Sq lead Minor Zhat O
-- statement:
--   The Bridge construction uses the norm Sq lead Minor Zhat O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SBridge.lean#L212-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SBridge.lean#L212-L225

import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Bridge.normSq_leadMinor_ZhatO (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) (l : ℕ) (hl : l ≤ r + 1) :
    Complex.normSq (leadMinor (ZhatO k r z z' g) l hl) = Complex.normSq (leadMinor (Formalism.QuantumDeterminants.Zhat k r z z' g) l hl) := by sorry
