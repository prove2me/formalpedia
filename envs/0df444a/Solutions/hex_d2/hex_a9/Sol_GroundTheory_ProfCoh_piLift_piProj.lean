-- Prove2me | solution 1 for GroundTheory.ProfCoh.piLift_piProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:51:00.63754+00:00
-- url     : https://prove2.me/submissions/6fe040fc-fbf9-4d7b-9bae-c9f0ef49e64b

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom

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
variable {k : Type u} [CommRing k]
variable {ι : Type u} (K : ι → CochainComplex (ModuleCat.{u} k) ℕ)
namespace GroundTheory.ProfCoh
theorem _root_.solution {M : CochainComplex (ModuleCat.{u} k) ℕ} (g : ∀ v, M ⟶ K v) (v : ι) :
    piLift g ≫ piProj K v = g v :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
end GroundTheory.ProfCoh
