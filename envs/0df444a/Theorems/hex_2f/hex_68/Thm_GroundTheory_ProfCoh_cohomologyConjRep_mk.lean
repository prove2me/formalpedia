-- Prove2me | Theorems.hex_2f.hex_68.Thm_GroundTheory_ProfCoh_cohomologyConjRep_mk
-- name    : GroundTheory.ProfCoh.cohomologyConjRep_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:07.020248+00:00
-- url     : https://prove2.me/theorems/2f68e50d-4173-5a63-9863-dc5607792c8e
-- title:
--   Prof Coh: cohomology Conj Rep mk
-- statement:
--   The Prof Coh construction uses the cohomology Conj Rep mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L93-L96

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace N]

theorem GroundTheory.ProfCoh.cohomologyConjRep_mk (n : ℕ) (g : G) (x : cohomology (Rep.res N.subtype A) n) :
    cohomologyConjRep A N n (g : G ⧸ N) x = (cohomologyConj A N n g).hom x := by sorry
