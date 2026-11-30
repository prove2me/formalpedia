-- Prove2me | Theorems.hex_0a.hex_19.Thm_P2M_GroundTheory_ProfCoh_mackeyIso_hom___cde1644a1da5
-- name    : P2M_GroundTheory_ProfCoh_mackeyIso_hom___cde1644a1da5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:46.036217+00:00
-- url     : https://prove2.me/theorems/0a19c3de-c455-5a14-bf58-b7cb5c725c90
-- title:
--   P2 M Ground Theory Prof Coh mackey Iso hom   cde1644a1da5: P2 M Ground Theory Prof Coh mackey Iso hom   cde1644a1da5
-- statement:
--   The P2 M Ground Theory Prof Coh mackey Iso hom   cde1644a1da5 construction uses the P2 M Ground Theory Prof Coh mackey Iso hom   cde1644a1da5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula.lean#L236-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula.lean#L236-L240

import Mathlib
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula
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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G) (N : Rep.{u} k U)
variable [Fintype (MackeyDoubleCoset U ι)]

theorem P2M_GroundTheory_ProfCoh_mackeyIso_hom___cde1644a1da5 (d : MackeyDoubleCoset U ι) :
    (mackeyIso U ι N).hom ≫ biproduct.π (fun d : MackeyDoubleCoset U ι => mackeySummand U ι N d.out) d =
      mackeyProj U ι N d.out := by sorry

alias «GroundTheory».«ProfCoh».«mackeyIso_hom_π» := P2M_GroundTheory_ProfCoh_mackeyIso_hom___cde1644a1da5
