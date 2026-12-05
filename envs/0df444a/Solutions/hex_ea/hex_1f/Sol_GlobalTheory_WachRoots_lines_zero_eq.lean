-- Prove2me | solution 1 for GlobalTheory.WachRoots.lines_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:53:55.291496+00:00
-- url     : https://prove2.me/submissions/a459b094-a0ab-4a76-89c9-15f1768515ef

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_a3.hex_1c.Thm_GlobalTheory_WachRoots_zc_X_pow_mul
import Theorems.hex_09.hex_a8.Thm_GlobalTheory_SenLines_Coords_lines_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
namespace GlobalTheory.WachRoots
theorem _root_.solution {r : ℕ} (U : Fin r → ℤ) (hU : ∀ a, 0 ≤ U a) (d : Fin r → M) (c : Fin r → F⟦X⟧) :
    lines (fun _ => 0) d c =
      lines U d ((Matrix.diagonal fun a => (X : F⟦X⟧) ^ (U a).toNat).mulVec c) := by
  funext m
  rw [lines_apply, lines_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_diagonal, add_zero, ← zc_X_pow_mul (c k) (U k).toNat m, Int.toNat_of_nonneg (hU k)]
end GlobalTheory.WachRoots
