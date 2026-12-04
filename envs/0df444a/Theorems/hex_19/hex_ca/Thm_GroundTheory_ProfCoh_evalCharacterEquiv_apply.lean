-- Prove2me | Theorems.hex_19.hex_ca.Thm_GroundTheory_ProfCoh_evalCharacterEquiv_apply
-- name    : GroundTheory.ProfCoh.evalCharacterEquiv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:23:12.484419+00:00
-- url     : https://prove2.me/theorems/19cae4ce-c0a2-5586-b0ed-30bb55c718d3
-- title:
--   Prof Coh: eval Character Equiv apply
-- statement:
--   The Prof Coh construction uses the eval Character Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyTwoIntAddEquivQZSymmApply.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyTwoIntAddEquivQZSymmApply.lean#L68-L70

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_bb.hex_88.Def_GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply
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
variable {G : Type*} [Group G] [TopologicalSpace G]

theorem GroundTheory.ProfCoh.evalCharacterEquiv_apply [IsTopologicalGroup G] {σ : G} (hσ : IsZHatGenerator σ)
    (χ : Additive G →ₜ+ QZ) : evalCharacterEquiv hσ χ = χ (Additive.ofMul σ) := by sorry

attribute [defeq] GroundTheory.ProfCoh.evalCharacterEquiv_apply
