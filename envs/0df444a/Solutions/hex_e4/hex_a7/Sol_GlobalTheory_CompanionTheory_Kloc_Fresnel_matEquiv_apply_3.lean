-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Kloc.Fresnel.matEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:26.877604+00:00
-- url     : https://prove2.me/submissions/bb03d6ce-31c2-4ef3-be4e-bd024d1e0979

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
theorem solution (u : Fin m → Fin n → ℂ) (p : Fin m × Fin n) :
    matEquiv m n u p = u p.1 p.2 := by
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
  | (try unfold matEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
