-- Prove2me | Theorems.hex_28.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_std_drop
-- name    : Formalism.MainNotions.BridgeLemma.std_drop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:00.524131+00:00
-- url     : https://prove2.me/theorems/28a5e6b3-5c27-5e44-9104-9f5268d6ccfa
-- title:
--   Bridge Lemma: std drop
-- statement:
--   The Bridge Lemma construction uses the std drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L11-L31

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants

theorem Formalism.MainNotions.BridgeLemma.std_drop {N : ℕ} (f : Fin N → ℝ) (g : ℝ) (hg : 0 ≤ g)
    (h : ∀ (s : ℕ) (hs : s + 1 < N), g < f ⟨s, by omega⟩ - f ⟨s + 1, hs⟩) :
    ∀ a b : Fin N, a < b → g < f a - f b := by sorry
