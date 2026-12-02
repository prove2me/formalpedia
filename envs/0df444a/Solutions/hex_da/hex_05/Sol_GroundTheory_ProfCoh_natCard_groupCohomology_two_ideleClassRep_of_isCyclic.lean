-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_of_isCyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:19:29.320553+00:00
-- url     : https://prove2.me/submissions/b9fe6278-81f3-4571-8595-513e904f5817

import Mathlib
import Definitions.hex_fe.hex_c0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_47.hex_7f.Def_GroundTheory_TateCohomology_HerbrandTate
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Theorems.hex_7a.hex_2b.Thm_GroundTheory_ProfCoh_natCard_tateCohomology_zero_ideleClassRep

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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable [IsCyclic Gal(L/K)]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    Nat.card (groupCohomology (ideleClassRep K L) 2) = finrank K L := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let e : groupCohomology (ideleClassRep K L) 2 ≅ tateCohomology (ideleClassRep K L) 0 :=
    ((TateCohomology.isoGroupCohomology 2).app (ideleClassRep K L)).symm ≪≫
      GroundTheory.GroupCoh.tateCohomologyPeriodicIso (ideleClassRep K L) hσ 0
  rw [Nat.card_congr e.toLinearEquiv.toEquiv]
  exact natCard_tateCohomology_zero_ideleClassRep σ hσ
end GroundTheory.ProfCoh
