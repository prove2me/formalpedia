-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_matVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:04:08.518138+00:00
-- url     : https://prove2.me/submissions/7c5c1ede-519c-4423-9c2e-4888840dac5d

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Theorems.hex_53.hex_81.Thm_GroundTheory_Automorphic_FourierWhittaker_matVec_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}
variable [DecidableEq ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (M : Matrix ι ι K) : Continuous (matVec M) := by
  refine continuous_pi fun i => ?_
  simp_rw [matVec_apply]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
end GroundTheory.Automorphic.FourierWhittaker
