-- Prove2me | Theorems.hex_17.hex_81.Thm_GlobalTheory_UnipFlagCore_raise_st
-- name    : GlobalTheory.UnipFlagCore.raise_st
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:00.724402+00:00
-- url     : https://prove2.me/theorems/17811535-e2da-5d34-a165-4196bab44e36
-- title:
--   Unip Flag Core: raise st
-- statement:
--   The Unip Flag Core construction uses the raise st property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L203-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L203-L209

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
variable {S : Type} [Ring S] {st : S →+ S}
variable {ι : Type} [Fintype ι] (ε : ι → S) (w : ι → ℤ)
variable {ε w}
omit [Fintype ι]

theorem GlobalTheory.UnipFlagCore.raise_st (hm : ∀ x y, st (x * y) = st y * st x) (hi : ∀ x, st (st x) = x)
    (hs : ∀ a, ∃ a', st (ε a) = ε a' ∧ w a' = - w a) (i : ℕ) {x : S} (hx : x ∈ raise ε w i) : st x ∈ raise ε w i := by sorry
