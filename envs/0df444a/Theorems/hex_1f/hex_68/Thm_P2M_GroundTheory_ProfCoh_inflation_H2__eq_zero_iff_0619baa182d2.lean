-- Prove2me | Theorems.hex_1f.hex_68.Thm_P2M_GroundTheory_ProfCoh_inflation_H2__eq_zero_iff_0619baa182d2
-- name    : P2M_GroundTheory_ProfCoh_inflation_H2__eq_zero_iff_0619baa182d2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:11.894414+00:00
-- url     : https://prove2.me/theorems/1f681b8d-79d5-50c2-963e-148b402366b0
-- title:
--   P2 M Ground Theory Prof Coh inflation H2  eq zero iff 0619baa182d2: P2 M Ground Theory Prof Coh inflation H2  eq zero iff 0619baa182d2
-- statement:
--   The P2 M Ground Theory Prof Coh inflation H2  eq zero iff 0619baa182d2 construction uses the P2 M Ground Theory Prof Coh inflation H2  eq zero iff 0619baa182d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L34-L72

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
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
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem P2M_GroundTheory_ProfCoh_inflation_H2__eq_zero_iff_0619baa182d2 (A : Rep.{u} k G) [IsDiscreteRep A] (U : OpenNormalSubgroup G)
    (z : cocycles₂ (A.quotientToInvariants (U : Subgroup G))) :
    (GroundTheory.ProfCoh.inflation A U 2).hom (H2π _ z) = 0 ↔
      ∃ f : G → A, IsLocallyConstant f ∧ ∀ g h : G,
        A.ρ g (f h) - f (g * h) + f g = (z ((g : G ⧸ (U : Subgroup G)), (h : G ⧸ (U : Subgroup G))) : A) := by sorry

alias «GroundTheory».«ProfCoh».«inflation_H2π_eq_zero_iff» := P2M_GroundTheory_ProfCoh_inflation_H2__eq_zero_iff_0619baa182d2
