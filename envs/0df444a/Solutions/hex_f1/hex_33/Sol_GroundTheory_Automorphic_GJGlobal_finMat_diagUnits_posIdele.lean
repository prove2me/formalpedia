-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.finMat_diagUnits_posIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:22:08.817636+00:00
-- url     : https://prove2.me/submissions/7a829024-29d6-4a40-9b81-e36520c0e2b1

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_bd.hex_56.Thm_GroundTheory_Automorphic_GJGlobal_finMat_apply
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_ee.hex_2b.Thm_GroundTheory_Automorphic_Reduction_posIdele_finite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits



set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    finMat ((Reduction.diagUnits n fun i => Reduction.posIdele (K := K) (ρ i) (hρ i) :
      AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) = 1 := by
  rw [Reduction.coe_diagUnits]
  refine Matrix.ext fun i j => ?_
  rw [finMat_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine RestrictedProduct.ext _ _ fun v => ?_
    exact Reduction.posIdele_finite (K := K) (ρ i) (hρ i) v
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rfl
end GroundTheory.Automorphic.GJGlobal
