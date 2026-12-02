-- Prove2me | Theorems.hex_1b.hex_e6.Thm_GroundTheory_ProfCoh_mackeyCohomologyEquiv_cohomologyMapAlong
-- name    : GroundTheory.ProfCoh.mackeyCohomologyEquiv_cohomologyMapAlong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:19.130663+00:00
-- url     : https://prove2.me/theorems/1be64d82-7da5-5112-8484-966784354bcf
-- title:
--   Prof Coh: mackey Cohomology Equiv cohomology Map Along
-- statement:
--   The Prof Coh construction uses the mackey Cohomology Equiv cohomology Map Along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/Cohomology.lean#L204-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/Cohomology.lean#L204-L212

import Mathlib
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_01.hex_9b.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Cohomology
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
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (V : OpenSubgroup G) (ι : H →ₜ* G) (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N]

theorem GroundTheory.ProfCoh.mackeyCohomologyEquiv_cohomologyMapAlong (n : ℕ)
    (c : cohomology (Rep.coind (V : Subgroup G).subtype N) n)
    (d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom) :
    mackeyCohomologyEquiv V ι N n ((cohomologyMapAlong ι.toMonoidHom (continuous_toMonoidHom ι)
        (𝟙 (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N))) n).hom c) d =
      (cohomologyMapAlong (mackeyConj (V : Subgroup G) ι.toMonoidHom d.out)
        (continuous_toMonoidHom (mackeyConjₜ V ι d.out)) (𝟙 _) n).hom ((shapiroMap V N n).hom c) := by sorry
