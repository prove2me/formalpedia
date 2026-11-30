-- Prove2me | Theorems.hex_04.hex_e9.Thm_GroundTheory_ProfCoh_cochainsMapAlong_mk_injective
-- name    : GroundTheory.ProfCoh.cochainsMapAlong_mk_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:47.987336+00:00
-- url     : https://prove2.me/theorems/04e90c99-442e-534b-a7d0-124e0f6b3228
-- title:
--   Prof Coh: cochains Map Along mk injective
-- statement:
--   The Prof Coh construction uses the cochains Map Along mk injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L129-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L129-L142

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
variable (A N)

theorem GroundTheory.ProfCoh.cochainsMapAlong_mk_injective (n : ℕ) :
    Function.Injective ((cochainsMapAlong (A := A.quotientToInvariants N) (B := A)
      (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N))).f n).hom := by sorry
