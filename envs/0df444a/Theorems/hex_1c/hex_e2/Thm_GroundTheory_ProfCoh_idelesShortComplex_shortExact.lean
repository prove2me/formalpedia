-- Prove2me | Theorems.hex_1c.hex_e2.Thm_GroundTheory_ProfCoh_idelesShortComplex_shortExact
-- name    : GroundTheory.ProfCoh.idelesShortComplex_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:03:00.466387+00:00
-- url     : https://prove2.me/theorems/1ce209cb-7581-530d-979a-e772c2d09721
-- title:
--   Prof Coh: ideles Short Complex short Exact
-- statement:
--   The Prof Coh construction uses the ideles Short Complex short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ClassLimitDefs.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ClassLimitDefs.lean#L62-L70

import Mathlib
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Definitions.hex_68.hex_fe.Def_GroundTheory_ProfiniteCohomology_GaloisModules_Discrete
import Definitions.hex_40.hex_3c.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_ClassLimitDefs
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
universe u
open CategoryTheory NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section

theorem GroundTheory.ProfCoh.idelesShortComplex_shortExact : idelesShortComplex.ShortExact := by sorry
