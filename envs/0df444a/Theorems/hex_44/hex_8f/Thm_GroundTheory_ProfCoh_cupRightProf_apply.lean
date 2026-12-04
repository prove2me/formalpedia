-- Prove2me | Theorems.hex_44.hex_8f.Thm_GroundTheory_ProfCoh_cupRightProf_apply
-- name    : GroundTheory.ProfCoh.cupRightProf_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:09.293156+00:00
-- url     : https://prove2.me/theorems/448f2367-3455-5f89-8ae7-0138cfdef5a8
-- title:
--   Prof Coh: cup Right Prof apply
-- statement:
--   The Prof Coh construction uses the cup Right Prof apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupGaloisDefs.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupGaloisDefs.lean#L24-L26

import Mathlib
import Definitions.hex_16.hex_77.Def_GroundTheory_ProfiniteCohomology_CyclicCupDefs
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_68.hex_fe.Def_GroundTheory_ProfiniteCohomology_GaloisModules_Discrete
import Definitions.hex_07.hex_7f.Def_GroundTheory_ProfiniteCohomology_CyclicCupGaloisDefs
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
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}

theorem GroundTheory.ProfCoh.cupRightProf_apply (h : p + q = n) (b : cohomology B q) (a : cohomology A p) :
    (cupRightProf h b).hom a = cup h a b := by sorry
