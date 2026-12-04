-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgHeA.TMapPf.isU_inner_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:38:51.791455+00:00
-- url     : https://prove2.me/submissions/51a07ebb-3e31-42c5-9133-8d35566a7b7a

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_6d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquareStatement
import Definitions.hex_a3.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMatrixCoefficientIntertwiner
import Theorems.hex_f9.hex_2c.Thm_GlobalTheory_CompanionTheory_RgHeA_TMapPf_isU_inner
import Theorems.hex_ed.hex_2f.Thm_GlobalTheory_CompanionTheory_RgHeA_TMapPf_isU_apply_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods PositivityTheory.RgHe.A
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA GlobalTheory.CompanionTheory.RgHeA.TMapPf
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  {ρ : Γ → (A →L[ℂ] A)}
namespace GlobalTheory.CompanionTheory.RgHeA.TMapPf
theorem _root_.solution (hU : IsU ρ) (k : Γ) (x y : A) : ⟪ρ k x, y⟫_ℂ = ⟪x, ρ k⁻¹ y⟫_ℂ := by
  conv_lhs => rw [← isU_apply_inv hU k y]
  exact isU_inner hU k x _
end GlobalTheory.CompanionTheory.RgHeA.TMapPf
