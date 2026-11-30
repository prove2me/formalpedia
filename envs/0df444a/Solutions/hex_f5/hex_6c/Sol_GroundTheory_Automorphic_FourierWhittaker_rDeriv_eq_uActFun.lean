-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.rDeriv_eq_uActFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:42:16.727403+00:00
-- url     : https://prove2.me/submissions/c1085db9-2ec7-4818-a956-2fc62889fb91

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_d5.hex_e2.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_06.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (Y : archLie K n) {ϕ : AdelicGLn.AdelicGL K n → ℂ}
    (hϕ : IsArchSmooth ϕ) :
    rDeriv Y ϕ = uActFun (UniversalEnvelopingAlgebra.ι ℝ ((isExpLieAlgebra K n).toLie Y))
      ⟨ϕ, hϕ⟩ := by
  funext g
  rw [← coe_uAction, uAction_ι_apply]
  rfl
end GroundTheory.Automorphic.FourierWhittaker
