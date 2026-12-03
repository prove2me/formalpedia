-- Prove2me | Theorems.hex_2d.hex_5e.Thm_PositivityTheory_Rg_Sw_WR_K_GB_TW_iter_smooth
-- name    : PositivityTheory.Rg.Sw.WR.K.GB.TW.iter_smooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T09:18:57.336349+00:00
-- url     : https://prove2.me/theorems/2d5ee551-e451-592d-9452-ea85c04054fa
-- title:
--   TW: iter smooth
-- statement:
--   The TW construction uses the iter smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MollifiedIntegrability/GBTwist.lean#L225-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MollifiedIntegrability/GBTwist.lean#L225-L230

import Mathlib
import Definitions.hex_40.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Lagr
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_GBTwist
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
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.K PositivityTheory.Rg.Sw.WR.K.GB
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR
open PositivityTheory.Rg.Sw.WR.K.GB.TW
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.WR.K.GB.TW.iter_smooth : ∀ (N : ℕ) {c : ℕ → E n → ℂ}, (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c j)) →
    ∀ j, ContDiff ℝ (⊤ : ℕ∞) ((TDelta^[N] c) j)
  := by sorry
