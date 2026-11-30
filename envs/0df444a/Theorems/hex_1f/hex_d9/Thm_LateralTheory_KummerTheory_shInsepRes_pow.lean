-- Prove2me | Theorems.hex_1f.hex_d9.Thm_LateralTheory_KummerTheory_shInsepRes_pow
-- name    : LateralTheory.KummerTheory.shInsepRes_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:26:46.782844+00:00
-- url     : https://prove2.me/theorems/1fd97061-3679-5d08-9590-ff6aa901b841
-- title:
--   Kummer Theory: sh Insep Res pow
-- statement:
--   The Kummer Theory construction uses the sh Insep Res pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepResPf.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepResPf.lean#L13-L31

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_b9.hex_7e.Def_Development_EtaleCohomology_KummerTheory_SHInsepResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Polynomial
open LateralTheory LateralTheory.KummerTheory
variable (κ K A : Type) [Field κ] [Field K] [Algebra κ K] [IsPurelyInseparable κ K] [CommRing A]
  [Algebra κ A]

theorem LateralTheory.KummerTheory.shInsepRes_pow [Nontrivial (A ⊗[κ] K)] (y : A ⊗[κ] K) :
    ∃ n : ℕ, ∃ a : A, y ^ (ringExpChar κ) ^ n = algebraMap A (A ⊗[κ] K) a := by sorry
