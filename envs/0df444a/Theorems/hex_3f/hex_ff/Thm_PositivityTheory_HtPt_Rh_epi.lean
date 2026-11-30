-- Prove2me | Theorems.hex_3f.hex_ff.Thm_PositivityTheory_HtPt_Rh_epi
-- name    : PositivityTheory.HtPt.Rh.epi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:27:34.757803+00:00
-- url     : https://prove2.me/theorems/3fffce8e-b234-4940-98c1-29a43aab7537
-- title:
--   Rh: epi
-- statement:
--   The Rh construction uses the epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/EqOfProdEq.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/EqOfProdEq.lean#L8-L11

import Mathlib
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh

theorem PositivityTheory.HtPt.Rh.epi : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B], (∀ b : B, b ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] b) → Function.Surjective (algebraMap A B) := by sorry
