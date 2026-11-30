-- Prove2me | Theorems.hex_13.hex_af.Thm_P2M_GroundTheory_ProfCoh_finite_cohomology_X__succ_4fc36ea9c7cd
-- name    : P2M_GroundTheory_ProfCoh_finite_cohomology_X__succ_4fc36ea9c7cd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:59.719324+00:00
-- url     : https://prove2.me/theorems/13af1ae5-ce05-5d3a-9ff8-26c4e8d08785
-- title:
--   P2 M Ground Theory Prof Coh finite cohomology X  succ 4fc36ea9c7cd: P2 M Ground Theory Prof Coh finite cohomology X  succ 4fc36ea9c7cd
-- statement:
--   The P2 M Ground Theory Prof Coh finite cohomology X  succ 4fc36ea9c7cd construction uses the P2 M Ground Theory Prof Coh finite cohomology X  succ 4fc36ea9c7cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L22-L29

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_a7.hex_8a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem P2M_GroundTheory_ProfCoh_finite_cohomology_X__succ_4fc36ea9c7cd {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] (hS : S.ShortExact) (r : ℕ)
    [Finite (cohomology S.X₃ r)] [Finite (cohomology S.X₂ (r + 1))] :
    Finite (cohomology S.X₁ (r + 1)) := by sorry

alias «GroundTheory».«ProfCoh».«finite_cohomology_X₁_succ» := P2M_GroundTheory_ProfCoh_finite_cohomology_X__succ_4fc36ea9c7cd
