-- Prove2me | Theorems.hex_23.hex_6e.Thm_GlobalTheory_OddFrame_slash_neg_of_even
-- name    : GlobalTheory.OddFrame.slash_neg_of_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:19.181821+00:00
-- url     : https://prove2.me/theorems/236e5b53-1d97-426c-8e33-a94086c5beb1
-- title:
--   Odd Frame: slash neg of even
-- statement:
--   The Odd Frame construction uses the slash neg of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L54-L55

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.slash_neg_of_even {k : ℤ} (hk : Even k) (f : ℍ → ℂ) (x : SL(2, ℤ)) : f ∣[k] (-x) = f ∣[k] x := by sorry
