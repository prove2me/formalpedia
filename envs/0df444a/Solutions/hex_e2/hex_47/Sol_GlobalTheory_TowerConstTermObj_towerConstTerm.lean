-- Prove2me | solution 1 for GlobalTheory.TowerConstTermObj.towerConstTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:49:16.967494+00:00
-- url     : https://prove2.me/submissions/63b99dde-2361-410a-a974-6c5af1fd6a34

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilCompatibleOfSameSplittingCharacterStatement
import Definitions.hex_ac.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftConstantTermCompatibleWeilStatement
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstantTermLiftIsotropicSubspace
import Theorems.hex_a2.hex_2b.Thm_GlobalTheory_T_thetaLift_constantTerm_compatibleWeil
import Theorems.hex_7d.hex_c1.Thm_GlobalTheory_T_weilCompatible_of_sameSplittingCharacter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TowerConstTermObj
namespace GlobalTheory.TowerConstTermObj
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.TowerConstTerm D := by

  intro D V V' W r C B hsplit ψ χS χT χT' ω ω' hω hω'
  have hcomp : GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.Compatible ψ V V' W C B ω ω' :=
    GlobalTheory.T.weilCompatible_of_sameSplittingCharacter D V V' W r C B hsplit ψ χS χT χT' ω ω' hω hω'
  exact GlobalTheory.T.thetaLift_constantTerm_compatibleWeil D V V' W r C B hsplit ψ χS χT χS χT' ω ω' hω hω' hcomp
end GlobalTheory.TowerConstTermObj
