-- Prove2me | Theorems.hex_11.hex_01.Thm_GroundTheory_ProfCoh_charP_end_of_nsmul
-- name    : GroundTheory.ProfCoh.charP_end_of_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:02:23.247502+00:00
-- url     : https://prove2.me/theorems/110109f6-581d-4ad2-9ebf-6d0e3d43bc33
-- title:
--   Prof Coh: char P end of nsmul
-- statement:
--   The Prof Coh construction uses the char P end of nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L221-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L221-L235

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {A : Type*} [AddCommGroup A] [Module k A]

theorem GroundTheory.ProfCoh.charP_end_of_nsmul [Nontrivial A] {p : ℕ} [hp : Fact p.Prime] (h : ∀ a : A, p • a = 0) :
    CharP (Module.End k A) p := by sorry
