-- Prove2me | solution 3 for GroundTheory.Automorphic.FourierWhittaker.mulVec_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:04:55.999756+00:00
-- url     : https://prove2.me/submissions/05be3932-cc75-406b-9a37-dbd2e0db2caa

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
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
theorem solution {j : ℕ} (h : GL (Fin j) K) (x : Fin j → 𝔸[K]) :
    ((((Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) h)⁻¹ : GL (Fin j) 𝔸[K])) :
      Matrix (Fin j) (Fin j) 𝔸[K]).mulVec x = matVec ((h⁻¹ : GL (Fin j) K) : Matrix (Fin j) (Fin j) K) x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
