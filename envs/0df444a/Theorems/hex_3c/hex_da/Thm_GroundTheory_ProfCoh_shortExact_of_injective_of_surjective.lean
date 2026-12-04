-- Prove2me | Theorems.hex_3c.hex_da.Thm_GroundTheory_ProfCoh_shortExact_of_injective_of_surjective
-- name    : GroundTheory.ProfCoh.shortExact_of_injective_of_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:02:52.882482+00:00
-- url     : https://prove2.me/theorems/3cda0697-aa89-5561-9d60-beea8938460c
-- title:
--   Prof Coh: short Exact of injective of surjective
-- statement:
--   The Prof Coh construction uses the short Exact of injective of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ClassLimitDefs.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ClassLimitDefs.lean#L51-L60

import Mathlib
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Definitions.hex_68.hex_fe.Def_GroundTheory_ProfiniteCohomology_GaloisModules_Discrete
import Definitions.hex_40.hex_3c.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_ClassLimitDefs
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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

theorem GroundTheory.ProfCoh.shortExact_of_injective_of_surjective {k G : Type u} [CommRing k] [Group G]
    (S : ShortComplex (Rep.{u} k G)) (hf : Function.Injective S.f.hom)
    (hex : ∀ b, S.g.hom b = 0 → ∃ a, S.f.hom a = b) (hg : Function.Surjective S.g.hom) :
    S.ShortExact := by sorry
