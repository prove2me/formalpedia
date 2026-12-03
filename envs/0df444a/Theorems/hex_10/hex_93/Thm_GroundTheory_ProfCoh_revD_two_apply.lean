-- Prove2me | Theorems.hex_10.hex_93.Thm_GroundTheory_ProfCoh_revD_two_apply
-- name    : GroundTheory.ProfCoh.revD_two_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:51.357918+00:00
-- url     : https://prove2.me/theorems/10939cbb-33aa-55bc-a95e-5bec9a55f9b2
-- title:
--   Prof Coh: rev D two apply
-- statement:
--   The Prof Coh construction uses the rev D two apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L123-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L123-L151

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}

theorem GroundTheory.ProfCoh.revD_two_apply (f : (Fin 2 → G) → A) (a b c : G) :
    (inhomogeneousCochains.d A 2).hom f ![a, b, c] =
      A.ρ a (f ![b, c]) - f ![a * b, c] + f ![a, b * c] - f ![a, b] := by sorry
