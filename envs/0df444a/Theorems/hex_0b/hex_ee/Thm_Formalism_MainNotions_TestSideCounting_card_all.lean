-- Prove2me | Theorems.hex_0b.hex_ee.Thm_Formalism_MainNotions_TestSideCounting_card_all
-- name    : Formalism.MainNotions.TestSideCounting.card_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:27:49.374498+00:00
-- url     : https://prove2.me/theorems/0bee5671-ecca-537f-baa9-aaea46a37612
-- title:
--   Test Side Counting: card all
-- statement:
--   The Test Side Counting construction uses the card all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TestSideCounting.lean#L321-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TestSideCounting.lean#L321-L397

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Theorems.hex_90.hex_1d.Thm_Formalism_L2_G_Model_card_SSZ
import Theorems.hex_e3.hex_b8.Thm_Formalism_L2_G_Model_card_ssIdx
import Theorems.hex_31.hex_3c.Thm_Formalism_L2_G_Model_intl_zero
import Theorems.hex_cb.hex_02.Thm_Formalism_L2_G_Model_weylQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases Formalism.CountingSumsFrames
open Formalism.L2.G.Model (Intl SSZ intl_zero card_SSZ card_ssIdx weylQ)
open Formalism.MainNotions.Pf14 (restW dT flW flatDeg vecE remainingWeightVectorCount)

theorem Formalism.MainNotions.TestSideCounting.card_all {n' m : ℕ} (hm : 2 ≤ m) (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hdom : IsDominant lam0) :
    ((Nat.card (∀ s : Fin n', ↥(Xs m (decide (s ∈ TT)) (vecE n' s) (nuOf (lamAt (restW TT lam0) s)))) : ℕ) : ℚ) =
      remainingWeightVectorCount TT lam0 := by sorry
