-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_quotientToInvariants_galAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:13.151153+00:00
-- url     : https://prove2.me/submissions/541d8b68-7c82-4821-9f50-0175d168d005

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_32.hex_32.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_galois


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
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U : OpenNormalSubgroup Gal(L/K))
    {n : ℕ} (hn : n ≠ 0) :
    IsZero (groupCohomology ((galAdd K L).quotientToInvariants (U : Subgroup Gal(L/K))) n) :=
  (isZero_groupCohomology_galois K (fixedField (U : Subgroup Gal(L/K))) hn).of_iso
    (groupCohomologyQuotientGalAddIso U n)
end GroundTheory.ProfCoh
