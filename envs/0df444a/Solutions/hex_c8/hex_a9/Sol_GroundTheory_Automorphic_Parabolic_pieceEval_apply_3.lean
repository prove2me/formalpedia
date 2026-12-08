-- Prove2me | solution 3 for GroundTheory.Automorphic.Parabolic.pieceEval_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:11:04.368483+00:00
-- url     : https://prove2.me/submissions/b75490f7-777e-4f2b-adbb-c478a21dcf74

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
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
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
open MeasureTheory Measure
variable {w : Equiv.Perm (Fin n)}
theorem solution (σ : Representation ℂ (levi F n β) W)
    (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b))
    (f : indSpace (cellLeviSub F β δ w) (normInducing σ δ w)) :
    pieceEval w σ h f =
      (innerEquiv σ h).symm ((f : levi F n δ → innerJacquetSpace β δ w σ) 1) := by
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
  | (try unfold levi; try unfold innerJacquetSpace; first | rfl | simp_all | ring | omega | grind | aesop)
