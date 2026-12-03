-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.leftId_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:49.773953+00:00
-- url     : https://prove2.me/submissions/b69cdaee-e7f8-42d4-98fd-0fc14f7d340f

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_f2.hex_c0.Thm_Formalism_MainNotions_N_KLift_smul_cancel
import Theorems.hex_0e.hex_43.Thm_Formalism_MainNotions_N_KLift_kappaL_inj
import Theorems.hex_c7.hex_71.Thm_Formalism_MainNotions_N_KLift_leftId_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution [Module.Finite (D.nd.O i) Dd.R'] (x : Dd.R') : Module.Free (D.nd.O i) (K.LeftId (D.nd.O i) x) := by
  haveI := leftId_finite i Dd x
  haveI : NoZeroSMulDivisors (D.nd.O i) (K.LeftId (D.nd.O i) x) :=
    ⟨fun {c p} h => by
      by_cases hc : c = 0
      · exact Or.inl hc
      right
      apply kappaL_inj i Dd x
      rw [map_zero]
      apply smul_cancel (⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩ : nonZeroDivisors (D.nd.O i))
      show c • kappaL i Dd x p = c • 0
      rw [← map_smul, h, map_zero, smul_zero]⟩
  exact Module.free_of_finite_type_torsion_free'
end Formalism.MainNotions.N.KLift
