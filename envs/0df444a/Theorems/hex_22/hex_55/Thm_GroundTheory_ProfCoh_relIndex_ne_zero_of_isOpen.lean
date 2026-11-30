-- Prove2me | Theorems.hex_22.hex_55.Thm_GroundTheory_ProfCoh_relIndex_ne_zero_of_isOpen
-- name    : GroundTheory.ProfCoh.relIndex_ne_zero_of_isOpen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:39:20.467467+00:00
-- url     : https://prove2.me/theorems/2255950a-0231-4a59-9617-9795ea8e80a1
-- title:
--   Prof Coh: rel Index ne zero of is Open
-- statement:
--   The Prof Coh construction uses the rel Index ne zero of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L87-L92

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.relIndex_ne_zero_of_isOpen [CompactSpace G] {V : Subgroup G} (hV : IsOpen (V : Set G))
    (U : Subgroup G) : V.relIndex U ≠ 0 := by sorry
