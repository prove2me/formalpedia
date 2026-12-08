-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Kloc.Fresnel.unitMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:19.715488+00:00
-- url     : https://prove2.me/submissions/7911788e-d88d-4e04-afa9-ee0fd06ac0bd

import Mathlib
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace SchwartzMap Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Kloc GlobalTheory.CompanionTheory.Kloc.Fresnel
variable {m n : ℕ}
theorem solution (ι : Type) [Fintype ι] (ω : ℂ) (hω : ‖ω‖ = 1) (x : EuclideanSpace ℂ ι) :
    unitMul ι ω hω x = ω • x := by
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
  | (try unfold unitMul; first | rfl | simp_all | ring | omega | grind | aesop)
