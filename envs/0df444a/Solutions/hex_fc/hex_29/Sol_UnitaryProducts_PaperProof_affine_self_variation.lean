-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_self_variation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:18:26.823198+00:00
-- url     : https://prove2.me/submissions/59545738-d2da-4f9b-9a32-48b46e878e9e

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_96.hex_17.Thm_UnitaryProducts_PaperProof_contDiffOn_frameOp
public import Theorems.hex_35.hex_b1.Thm_UnitaryProducts_PaperProof_contDiff_jumpSegment
public import Theorems.hex_97.hex_59.Thm_UnitaryProducts_PaperProof_unified_increment_integral_via_ftc
public import Theorems.hex_70.hex_77.Thm_UnitaryProducts_PaperProof_width_jumpSegment
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w η : ℝ} (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp (jumpSegment A B t) (B - A)) J s‖ ≤
        η * ‖B - A‖ ^ 2) :
    ‖frameOp B (B - A) - frameOp A (B - A)‖ ≤ η * ‖B - A‖ ^ 2 := by
  have hFc : ContDiffOn ℝ 1 (fun t ↦ frameOp (jumpSegment A B t) (B - A)) J :=
    contDiffOn_frameOp hw (fun s _ ↦ isHermitian_jumpSegment hA hB s)
      (fun s hs ↦ width_jumpSegment hA hB hAw hBw hs)
      ((contDiff_jumpSegment A B).of_le (by simp)).contDiffOn contDiffOn_const
  have hi := unified_increment_integral_via_ftc hFc hpoint intervalIntegrable_const
    (show (0 : ℝ) ∈ J by norm_num) (show (1 : ℝ) ∈ J by norm_num) zero_le_one
  simpa [jumpSegment] using hi
end UnitaryProducts.PaperProof
