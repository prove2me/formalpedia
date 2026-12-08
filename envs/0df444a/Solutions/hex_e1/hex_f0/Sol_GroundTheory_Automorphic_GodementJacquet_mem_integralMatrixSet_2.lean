-- Prove2me | solution 2 for GroundTheory.Automorphic.GodementJacquet.mem_integralMatrixSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:30.495997+00:00
-- url     : https://prove2.me/submissions/98976b3e-e3b6-4d11-b041-afbff6f8b78d

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
theorem solution {X : Matrix (Fin n) (Fin n) F} :
    X ∈ integralMatrixSet F n ↔ ∀ i j, X i j ∈ 𝒪[F] := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold integralMatrixSet; first | tauto | simp_all | grind | aesop)
