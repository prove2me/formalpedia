-- Prove2me | solution 2 for GlobalTheory.strongContragredient_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.764679+00:00
-- url     : https://prove2.me/submissions/2db1242f-2ee6-480e-8f47-9f8b6876c57f

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormDetStrongContragredientDomRestrictAnnihilato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory
variable {𝕜 : Type*} [RCLike 𝕜]
variable {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
open InnerProductSpace
variable [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 X]
theorem solution (T : V ≃ₗ[𝕜] W) (φ : StrongDual 𝕜 V) (y : W) :
    strongContragredient T φ y = φ (T.symm y) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold strongContragredient; try unfold T.symm; first | rfl | simp_all | ring | omega | grind | aesop)
