-- Prove2me | Theorems.hex_41.hex_62.Thm_PositivityTheory_RgJS_completeHomogeneousGenerating_term_eq
-- name    : PositivityTheory.RgJS.completeHomogeneousGenerating.term_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:34:04.244528+00:00
-- url     : https://prove2.me/theorems/4162ffc8-9e28-5b02-93ac-8e2207d68930
-- title:
--   complete Homogeneous Generating: term eq
-- statement:
--   The complete Homogeneous Generating construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/HGenerators/CompleteHomogeneousGenerating.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/HGenerators/CompleteHomogeneousGenerating.lean#L65-L72

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_2e.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_HGenerators_CompleteHomogeneousGenerating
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
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.completeHomogeneousGenerating

theorem PositivityTheory.RgJS.completeHomogeneousGenerating.term_eq (m : ℕ) (α : Fin m → ℂ) (u : ℂ) (p : ℕ) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple m p, ∏ i, (α i * u) ^ k i = hN p α * u ^ p := by sorry
