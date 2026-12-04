-- Prove2me | Theorems.hex_36.hex_31.Thm_GroundTheory_ProfCoh_coe_invariantsNormLE
-- name    : GroundTheory.ProfCoh.coe_invariantsNormLE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:21.922478+00:00
-- url     : https://prove2.me/theorems/3631572a-70dc-5f2e-9889-e3504a68a5cb
-- title:
--   Prof Coh: coe invariants Norm LE
-- statement:
--   The Prof Coh construction uses the coe invariants Norm LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L213-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L213-L217

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Mathlib
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_53.hex_a6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolNorm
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
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (C : Rep ℤ G)
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

theorem GroundTheory.ProfCoh.coe_invariantsNormLE {U V : OpenSubgroup G} (h : V ≤ U)
    (a : (Rep.res (V : Subgroup G).subtype C).ρ.invariants) :
    (invariantsNormLE C h a : C) =
      ∑ c : (U : Subgroup G) ⧸ (openSubgroupOf U V : Subgroup (U : Subgroup G)), C.ρ c.out (a : C) := by sorry
