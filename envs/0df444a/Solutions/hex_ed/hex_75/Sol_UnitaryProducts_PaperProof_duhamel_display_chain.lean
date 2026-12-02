-- Prove2me | solution 1 for UnitaryProducts.PaperProof.duhamel_display_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:21.047285+00:00
-- url     : https://prove2.me/submissions/6c52b78c-b6f7-4fa4-8665-b6c032e45622

module
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Theorems.hex_cc.hex_1d.Thm_UnitaryProducts_Prose_unitary_difference_norm


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {K G U V : ℝ → 𝕄} {a b : ℝ} (hab : a ≤ b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hidentity : star (U b) * V b - 1 =
      ∫ t in a..b, I • (star (U t) * (K t - G t) * V t)) :
    ‖V b - U b‖ = ‖star (U b) * V b - 1‖ ∧
    ‖star (U b) * V b - 1‖ =
      ‖∫ t in a..b, I • (star (U t) * (K t - G t) * V t)‖ ∧
    ‖∫ t in a..b, I • (star (U t) * (K t - G t) * V t)‖ ≤
      ∫ t in a..b, ‖K t - G t‖ := by
  have mem (W : 𝕄) := (Matrix.mem_unitaryGroup_iff' (A := W)).mpr
  refine ⟨Prose.unitary_difference_norm ⟨U b, mem _ (hU.2.2.1 b ⟨hab, le_rfl⟩)⟩ (V b),
    congrArg norm hidentity, ?_⟩
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
    (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le hab] at ht
  rw [norm_smul, Complex.norm_I, one_mul,
    CStarRing.norm_mul_mem_unitary _ (mem _ (hV.2.2.1 t ht)),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem
      (mem _ (hU.2.2.1 t ht)))]
end UnitaryProducts.PaperProof
