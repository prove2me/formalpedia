-- Prove2me | solution 3 for GlobalTheory.TorsionForm.FlatAcyc.dbar_eq_half_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:53.719572+00:00
-- url     : https://prove2.me/submissions/83104d84-7856-4b40-995c-1d7dbe185ca8

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {g : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℂ W]
  [SMulCommClass ℝ ℂ W] [ContinuousConstSMul ℂ W]
theorem solution (F : (Fin g → ℂ) → W) (z v : Fin g → ℂ) :
    d01 F z v = (1 / 2 : ℂ) • (fderiv ℝ F z v + Complex.I • fderiv ℝ F z (Complex.I • v)) := by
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
  | (try unfold fderiv; try unfold Complex.I; first | rfl | omega | ring | norm_num | simp_all | grind)
