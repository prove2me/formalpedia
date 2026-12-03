-- Prove2me | Theorems.hex_17.hex_77.Thm_GroundTheory_ProfCoh_revLC_two_sub
-- name    : GroundTheory.ProfCoh.revLC_two_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T00:44:46.451484+00:00
-- url     : https://prove2.me/theorems/17778c45-643f-55ea-b51e-eecfb036b7d1
-- title:
--   Prof Coh: rev LC two sub
-- statement:
--   The Prof Coh construction uses the rev LC two sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L321-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L321-L327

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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.revLC_two_sub (x : (cochainsComplex A).X 2) (hx : ((cochainsComplex A).d 2 3).hom x = 0) :
    ((revLC A).f 2).hom x - x = ((cochainsComplex A).d 1 2).hom (revHtpyTwoLC x) := by sorry
