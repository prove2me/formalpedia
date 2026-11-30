-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_stepCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:45:22.367128+00:00
-- url     : https://prove2.me/submissions/cdb06f6c-699f-4226-8d59-a707ee28af84

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_e0.hex_f3.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_setIntegral_vecDomain
import Theorems.hex_6b.hex_e0.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_colGL
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_bc.hex_bd.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_adelicChar_neg_pair
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (k : ℕ) {F : AdelicGLn.AdelicGL K n → ℂ} (hF : Continuous F) :
    Continuous (stepCoeff k F) := by
  unfold stepCoeff vecCoeff
  haveI : LocallyCompactSpace (AdelicGLn.AdelicGL K n) := AdelicGLn.locallyCompactSpace K n
  exact continuous_setIntegral_vecDomain (H := fun g x => F (colGL k x * g) *
    (GroundTheory.Global.adelicChar K (-pair (lastVec k) x) : ℂ))
    ((hF.comp ((continuous_colGL k).comp continuous_snd |>.mul continuous_fst)).mul
      ((continuous_adelicChar_neg_pair _).comp continuous_snd))
end GroundTheory.Automorphic.FourierWhittaker
