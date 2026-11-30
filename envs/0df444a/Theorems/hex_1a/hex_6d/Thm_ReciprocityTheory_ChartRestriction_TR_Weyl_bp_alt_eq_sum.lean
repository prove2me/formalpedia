-- Prove2me | Theorems.hex_1a.hex_6d.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_alt_eq_sum
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.bp_alt_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:29.542947+00:00
-- url     : https://prove2.me/theorems/1a6d5858-0494-43c3-b3e3-722a1937de4a
-- title:
--   Weyl: bp alt eq sum
-- statement:
--   The Weyl construction uses the bp alt eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/BlockP.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/BlockP.lean#L99-L105

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.bp_alt_eq_sum {K : Type*} [Field K] (n : ℕ) (a : Fin n → ℤ) (t : Fin n → K) :
    alt n a t = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, t (σ i) ^ a i := by sorry
