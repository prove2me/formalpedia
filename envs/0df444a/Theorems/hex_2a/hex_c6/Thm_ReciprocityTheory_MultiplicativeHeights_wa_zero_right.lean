-- Prove2me | Theorems.hex_2a.hex_c6.Thm_ReciprocityTheory_MultiplicativeHeights_wa_zero_right
-- name    : ReciprocityTheory.MultiplicativeHeights.wa_zero_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T11:05:23.868644+00:00
-- url     : https://prove2.me/theorems/2ac612bb-bb04-571b-b7a6-e166015967fb
-- title:
--   Multiplicative Heights: wa zero right
-- statement:
--   The Multiplicative Heights construction uses the wa zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegAA.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegAA.lean#L37-L39

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_53.hex_ed.Def_ReciprocityTheory_SemistableReduction_SemiDegAA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Module

theorem ReciprocityTheory.MultiplicativeHeights.wa_zero_right {K : Type} [Field K] [NumberField K] {r : ℕ} (S : HermForm K r)
    (x : Fin r → K) : S.h x 0 = 0 := by sorry
