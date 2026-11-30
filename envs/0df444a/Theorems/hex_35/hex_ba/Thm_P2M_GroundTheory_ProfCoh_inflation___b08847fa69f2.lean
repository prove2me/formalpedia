-- Prove2me | Theorems.hex_35.hex_ba.Thm_P2M_GroundTheory_ProfCoh_inflation___b08847fa69f2
-- name    : P2M_GroundTheory_ProfCoh_inflation___b08847fa69f2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:03.373967+00:00
-- url     : https://prove2.me/theorems/35ba74a6-cada-5637-a7fb-f72d936507b5
-- title:
--   P2 M Ground Theory Prof Coh inflation   b08847fa69f2: P2 M Ground Theory Prof Coh inflation   b08847fa69f2
-- statement:
--   The P2 M Ground Theory Prof Coh inflation   b08847fa69f2 construction uses the P2 M Ground Theory Prof Coh inflation   b08847fa69f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L37-L41

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (U : OpenNormalSubgroup G) {p q n : ℕ}

theorem P2M_GroundTheory_ProfCoh_inflation___b08847fa69f2 (A : Rep.{u} k G) [IsDiscreteRep A]
    (z : groupCohomology.cocycles (A.quotientToInvariants (U : Subgroup G)) p) :
    inflation A U p (groupCohomology.π _ p z) =
      cohomologyπ A p (HomologicalComplex.cyclesMap (inflationCochains A U) p z) := by sorry

alias «GroundTheory».«ProfCoh».«inflation_π» := P2M_GroundTheory_ProfCoh_inflation___b08847fa69f2
