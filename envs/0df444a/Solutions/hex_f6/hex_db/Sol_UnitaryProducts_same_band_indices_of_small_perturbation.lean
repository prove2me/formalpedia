-- Prove2me | solution 1 for UnitaryProducts.same_band_indices_of_small_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:25.945357+00:00
-- url     : https://prove2.me/submissions/5ccf5778-74de-4c41-b1f1-665a30f0131a

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
public import Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {m r γ : ℝ}
    (hg : HasGap hA m r γ) (hsmall : ‖A - D‖ < γ / 2) (i : Fin d) :
    |hA.eigenvalues i-m| ≤ r ↔ |hD.eigenvalues i-m| ≤ r+γ/2 := by
  have key : |(|hA.eigenvalues i-m|)-(|hD.eigenvalues i-m|)| ≤ ‖A-D‖ :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      (by rw [sub_sub_sub_cancel_right]; exact abs_eigenvalues_sub_le hA hD i)
  rw [abs_le] at key
  -- The second case of `hg i` is vacuous (not inconsistent: the hypotheses hold with `A = D`): an
  -- eigenvalue of `A` beyond the collar would, by Weyl, put `λ_i(D)` beyond `r + γ/2`.
  exact ⟨fun hi ↦ by linarith [key.1], fun hi ↦ (hg i).resolve_right fun h ↦ by linarith [key.2]⟩
end UnitaryProducts
