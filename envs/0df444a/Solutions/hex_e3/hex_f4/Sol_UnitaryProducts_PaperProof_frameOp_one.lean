-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameOp_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:17.276616+00:00
-- url     : https://prove2.me/submissions/75f7d123-ef29-4bfd-8c79-c9bc54dfa017

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
public import Theorems.hex_39.hex_e8.Thm_UnitaryProducts_frameOp_eq_eigenbasis
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw : w < 2 * π) (hwidth : ∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w) :
    frameOp H (1 : 𝕄) = (1 / 12 : ℂ) • (1 : 𝕄) := by
  rw [frameOp_eq_eigenbasis hH hw (eigen_interval hH hwidth)]
  have hu : star (hH.eigenvectorUnitary : 𝕄) * (hH.eigenvectorUnitary : 𝕄) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have he : Matrix.of (fun a b ↦
      (frameMult (hH.eigenvalues a - hH.eigenvalues b) : ℂ) *
        (star (hH.eigenvectorUnitary : 𝕄) * (1 : 𝕄) * hH.eigenvectorUnitary) a b) =
      (1 / 12 : ℂ) • (1 : 𝕄) := by
    rw [mul_one, hu]
    ext p q
    by_cases hpq : p = q
    · subst q; simp [frameMult]
    · simp [hpq]
  rw [he, mul_smul_comm, smul_mul_assoc, mul_one,
    ← Unitary.coe_star, Unitary.coe_mul_star_self hH.eigenvectorUnitary]
end UnitaryProducts.PaperProof
