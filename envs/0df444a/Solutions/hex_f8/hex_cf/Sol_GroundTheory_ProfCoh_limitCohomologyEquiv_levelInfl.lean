-- Prove2me | solution 1 for GroundTheory.ProfCoh.limitCohomologyEquiv_levelInfl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:14:33.235904+00:00
-- url     : https://prove2.me/submissions/2b39da77-0630-4f9c-a221-65b928a09d46

import Mathlib
import Definitions.hex_84.hex_36.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
import Definitions.hex_e5.hex_c9.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsTrans
import Definitions.hex_63.hex_f2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Assembly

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
open CategoryTheory NumberField GroundTheory.Global FiniteSubfield IdeleLimit DirectSum
noncomputable section
variable {K : FiniteSubfield} (n : ℕ)
attribute [instance] LevelDecomposition.grp
attribute [instance] LocalLimit.grp
variable {n} (D : LevelDecomposition K n) (T : LocalLimit D) (hn : 1 ≤ n)
namespace GroundTheory.ProfCoh
theorem _root_.solution (p : GLevel K) (y : cohomology (ideleRep K.1 p.1.1) n)
    (v : Place K.1) :
    limitCohomologyEquiv D T hn ((levelInfl K p.1 n).hom y) v =
      T.infl v p (D.e v p ((cohomologyMap (placeProj v) n).hom y)) := by
  change limitCohomologyHom D T hn _ v = _
  rw [limitCohomologyHom_levelInfl, levelSum_apply]
end GroundTheory.ProfCoh
