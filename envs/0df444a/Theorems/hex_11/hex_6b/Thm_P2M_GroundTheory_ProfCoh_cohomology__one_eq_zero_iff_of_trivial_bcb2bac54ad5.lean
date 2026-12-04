-- Prove2me | Theorems.hex_11.hex_6b.Thm_P2M_GroundTheory_ProfCoh_cohomology__one_eq_zero_iff_of_trivial_bcb2bac54ad5
-- name    : P2M_GroundTheory_ProfCoh_cohomology__one_eq_zero_iff_of_trivial_bcb2bac54ad5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:00.915291+00:00
-- url     : https://prove2.me/theorems/116b7179-7280-5791-bd04-859f74f5a4df
-- title:
--   P2 M Ground Theory Prof Coh cohomology  one eq zero iff of trivial bcb2bac54ad5: P2 M Ground Theory Prof Coh cohomology  one eq zero iff of trivial bcb2bac54ad5
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology  one eq zero iff of trivial bcb2bac54ad5 construction uses the P2 M Ground Theory Prof Coh cohomology  one eq zero iff of trivial bcb2bac54ad5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L76-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L76-L92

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

theorem P2M_GroundTheory_ProfCoh_cohomology__one_eq_zero_iff_of_trivial_bcb2bac54ad5 (A : Rep.{u} k G) [IsDiscreteRep A]
    (hA : ∀ (g : G) (a : A), A.ρ g a = a) (z : cocycles A 1) :
    cohomologyπ A 1 z = 0 ↔ ∀ g : G, cochainOf A (cocycleι A 1 z) ![g] = 0 := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyπ_one_eq_zero_iff_of_trivial» := P2M_GroundTheory_ProfCoh_cohomology__one_eq_zero_iff_of_trivial_bcb2bac54ad5
