-- Prove2me | Theorems.hex_04.hex_5a.Thm_LateralTheory_KummerTheory_good_sub_mem
-- name    : LateralTheory.KummerTheory.good_sub_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:20.855131+00:00
-- url     : https://prove2.me/theorems/045afcc0-1eb7-5769-8160-bfeab9b2d853
-- title:
--   Kummer Theory: good sub mem
-- statement:
--   The Kummer Theory construction uses the good sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlaceResGoodPf.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlaceResGoodPf.lean#L14-L28

import Definitions.hex_3b.hex_3f.Def_Development_EtaleCohomology_KummerTheory_PlaceStepPf
import Definitions.hex_8f.hex_fb.Def_Development_EtaleCohomology_KummerTheory_PlaceResGoodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open LateralTheory LateralTheory.KummerTheory
attribute [local instance] Ideal.Quotient.field
variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : LocalSubring K)

theorem LateralTheory.KummerTheory.good_sub_mem (hA : PlaceGood k K A) (a : K) (ha : a ∈ A.toSubring) :
    ∃ c : k, (⟨a - algebraMap k K c, sub_mem ha (hA.1 c)⟩ : A.toSubring) ∈ maximalIdeal A.toSubring := by sorry
