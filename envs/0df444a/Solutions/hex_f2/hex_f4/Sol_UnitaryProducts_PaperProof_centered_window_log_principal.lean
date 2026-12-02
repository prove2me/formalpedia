-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_window_log_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:10.669482+00:00
-- url     : https://prove2.me/submissions/1a8ea9c6-d6bd-4d05-acb7-22929a5963a0

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_9b.hex_f6.Thm_UnitaryProducts_PaperProof_centered_log_principal
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H W : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (he : evol H 1 = W)
    (hwin : ∀ i, hH.eigenvalues i ∈ Icc (-w / 2) (-w / 2 + w)) :
    H = I • cfc Complex.log W ∧ ‖H‖ ≤ w / 2 := by
  have hn := norm_sub_smul_one_le_of_eigenvalues hH hw0 hwin
  have hnorm : ‖H‖ ≤ w / 2 := by
    simpa only [neg_div, neg_add_cancel, Complex.ofReal_zero, zero_smul, sub_zero] using hn
  exact ⟨he ▸ (centered_log_principal hH hw hnorm).1, hnorm⟩
end UnitaryProducts.PaperProof
