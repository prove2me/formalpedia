-- Prove2me | solution 1 for UnitaryProducts.PaperProof.phase_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:27:52.299164+00:00
-- url     : https://prove2.me/submissions/6d66909b-595a-4ca5-a808-8a0f77079a55

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (θ : ℝ) (X Y : 𝕄) :
    ‖Complex.exp ((θ : ℂ) * I) • X - Complex.exp ((θ : ℂ) * I) • Y‖ = ‖X - Y‖ := by
  rw [← smul_sub, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
end UnitaryProducts.PaperProof
