-- Prove2me | Theorems.hex_26.hex_11.Thm_GroundTheory_ProfCoh_cochainsMapAlong_tgCochain
-- name    : GroundTheory.ProfCoh.cochainsMapAlong_tgCochain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:47.829559+00:00
-- url     : https://prove2.me/theorems/26118ade-3017-5bf2-b2d0-ad0d8dec0765
-- title:
--   Prof Coh: cochains Map Along tg Cochain
-- statement:
--   The Prof Coh construction uses the cochains Map Along tg Cochain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L144-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L144-L152

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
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
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]
variable {A N} {x : N → A} {y : G → A}

theorem GroundTheory.ProfCoh.cochainsMapAlong_tgCochain (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y)
    (hyc : IsLocallyConstant y) :
    ((cochainsMapAlong (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N))).f 2).hom (tgCochain hx hy hyc) =
      ((cochainsComplex A).d 1 2).hom (liftCochain A hyc) := by sorry
