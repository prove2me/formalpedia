-- Prove2me | solution 3 for GroundTheory.Automorphic.Parabolic.mulRightLeviPar_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:19:43.92949+00:00
-- url     : https://prove2.me/submissions/8a5bd819-4259-417b-9046-1bcd51ec2cfa

import Mathlib
import Definitions.hex_39.hex_28.Def_GroundTheory_AutomorphicForms_AdmissibleInduction
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa MeasureTheory Measure Topology Set ValuativeRel Measures
open scoped NNReal
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α α' : Type*} [LinearOrder α] [LinearOrder α'] (γ : Fin n → α) (δ : Fin n → α')
variable {F n γ δ}
variable (F n γ δ)
variable {F n γ δ}
theorem solution (l : leviPar F n γ δ) :
    mulRightLeviPar F n γ δ l⁻¹ = (mulRightLeviPar F n γ δ l)⁻¹ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mulRightLeviPar; first | rfl | ring | abel | norm_num | simp_all | grind)
