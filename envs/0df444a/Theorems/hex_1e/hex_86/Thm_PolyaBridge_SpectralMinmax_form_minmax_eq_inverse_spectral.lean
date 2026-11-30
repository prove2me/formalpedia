-- Prove2me | Theorems.hex_1e.hex_86.Thm_PolyaBridge_SpectralMinmax_form_minmax_eq_inverse_spectral
-- name    : PolyaBridge.SpectralMinmax.form_minmax_eq_inverse_spectral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:19.825957+00:00
-- url     : https://prove2.me/theorems/1e867078-0603-5bb2-b177-9c8759f3eb3d
-- title:
--   Spectral Minmax: form minmax eq inverse spectral
-- statement:
--   The independently defined, ordered eigenvalues of the genuine form inverse
--   are the reciprocals of the form-domain min-max values.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6157-L6177
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6157-L6177

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem PolyaBridge.SpectralMinmax.form_minmax_eq_inverse_spectral (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (hJdense : DenseRange J) (hJcompact : IsCompactOperator J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hSym : ∀ u v, B u v = B v u) (hInfinite : ¬ Module.Finite ℝ H)
    {j : ℕ} (hj : 0 < j) :
    CoreMinmax.formMinmaxOn B J ⊤ j =
      ENNReal.ofReal ((CompactSpectral.spectralEigenvalue (CoerciveForm.formInverse J B hB) j)⁻¹) := by sorry
