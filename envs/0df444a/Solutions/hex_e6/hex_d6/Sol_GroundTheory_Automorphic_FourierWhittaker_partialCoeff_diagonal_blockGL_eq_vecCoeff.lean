-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.partialCoeff_diagonal_blockGL_eq_vecCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:57:15.416435+00:00
-- url     : https://prove2.me/submissions/2647dd43-c121-47ab-b90a-fa475f064051

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_b8.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_of_lt
import Theorems.hex_39.hex_17.Thm_GroundTheory_Automorphic_FourierWhittaker_stepCoeff_diagonal_blockGL
import Theorems.hex_ed.hex_93.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_succ_diagonal_colGL
import Theorems.hex_97.hex_e0.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_succ_diagonal_blockGL
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul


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
open AutomorphicForm
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ}
    (hϕ : IsLeftInvariant ϕ) {k : ℕ} (hk : k < n) (γ : GL (Fin k) K) (g : AdelicGLn.AdelicGL K n) :
    partialCoeff ϕ k (AdelicGLn.diagonal K n (blockGL hk.le γ) * g) =
      vecCoeff (fun y => partialCoeff ϕ (k + 1) (colGL k y * g))
        (Matrix.vecMul (lastVec k) (γ : Matrix (Fin k) (Fin k) K)) := by
  rw [partialCoeff_of_lt ϕ hk]
  exact stepCoeff_diagonal_blockGL hk γ (partialCoeff_succ_diagonal_blockGL hϕ hk γ)
    (partialCoeff_succ_diagonal_colGL hϕ hk) g
end GroundTheory.Automorphic.FourierWhittaker
