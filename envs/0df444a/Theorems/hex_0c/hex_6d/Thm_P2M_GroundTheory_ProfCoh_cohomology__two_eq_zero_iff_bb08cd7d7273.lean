-- Prove2me | Theorems.hex_0c.hex_6d.Thm_P2M_GroundTheory_ProfCoh_cohomology__two_eq_zero_iff_bb08cd7d7273
-- name    : P2M_GroundTheory_ProfCoh_cohomology__two_eq_zero_iff_bb08cd7d7273
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:45.860292+00:00
-- url     : https://prove2.me/theorems/0c6de66c-ff2b-57fb-9049-5bb93611da0d
-- title:
--   P2 M Ground Theory Prof Coh cohomology  two eq zero iff bb08cd7d7273: P2 M Ground Theory Prof Coh cohomology  two eq zero iff bb08cd7d7273
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology  two eq zero iff bb08cd7d7273 construction uses the P2 M Ground Theory Prof Coh cohomology  two eq zero iff bb08cd7d7273 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L43-L62

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem P2M_GroundTheory_ProfCoh_cohomology__two_eq_zero_iff_bb08cd7d7273 (A : Rep.{u} k G) [IsDiscreteRep A] (z : cocycles A 2) :
    cohomologyπ A 2 z = 0 ↔ ∃ f : G → A, IsLocallyConstant f ∧ ∀ g h : G,
      cochainOf A (cocycleι A 2 z) ![g, h] = A.ρ g (f h) - f (g * h) + f g := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyπ_two_eq_zero_iff» := P2M_GroundTheory_ProfCoh_cohomology__two_eq_zero_iff_bb08cd7d7273
