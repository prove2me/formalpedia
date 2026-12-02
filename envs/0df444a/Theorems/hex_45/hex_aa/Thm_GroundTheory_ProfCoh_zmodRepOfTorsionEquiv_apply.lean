-- Prove2me | Theorems.hex_45.hex_aa.Thm_GroundTheory_ProfCoh_zmodRepOfTorsionEquiv_apply
-- name    : GroundTheory.ProfCoh.zmodRepOfTorsionEquiv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:11.908575+00:00
-- url     : https://prove2.me/theorems/45aaf709-d403-5b70-bc93-de47279050af
-- title:
--   Prof Coh: zmod Rep Of Torsion Equiv apply
-- statement:
--   The Prof Coh construction uses the zmod Rep Of Torsion Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L206-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L206-L207

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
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
open CategoryTheory groupCohomology
universe u
variable {G : Type} [Group G] (l : ℕ) (A : Rep.{0} (ULift.{0} ℤ) G)
  (hA : ∀ a : A, l • a = 0)

theorem GroundTheory.ProfCoh.zmodRepOfTorsionEquiv_apply (a : A) : zmodRepOfTorsionEquiv l A hA a = a := by sorry
