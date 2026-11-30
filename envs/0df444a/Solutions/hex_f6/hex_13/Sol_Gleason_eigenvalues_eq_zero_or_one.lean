-- Prove2me | solution 1 for Gleason.eigenvalues_eq_zero_or_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:49:14.933368+00:00
-- url     : https://prove2.me/submissions/b593b9fc-4b07-45c0-84a9-f8350ae7964a

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P)
    (hPh : P.IsHermitian) (i : Fin N) : hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
  set b := hPh.eigenvectorBasis with hb
  set l := hPh.eigenvalues i with hl
  have h1 : P *ᵥ (P *ᵥ ⇑(b i)) = (l * l) • ⇑(b i) := by
    rw [hPh.mulVec_eigenvectorBasis, Matrix.mulVec_smul, hPh.mulVec_eigenvectorBasis, smul_smul]
  have h2 : P *ᵥ (P *ᵥ ⇑(b i)) = l • ⇑(b i) := by
    rw [Matrix.mulVec_mulVec, hP.isIdempotentElem.eq, hPh.mulVec_eigenvectorBasis]
  have hne : (⇑(b i) : Fin N → ℂ) ≠ 0 := by
    intro h
    have := b.orthonormal.norm_eq_one i
    rw [show b i = 0 from by ext j; exact congrFun h j] at this
    simp at this
  have h3 : (l * l - l) • (⇑(b i) : Fin N → ℂ) = 0 := by
    rw [sub_smul, h1.symm.trans h2, sub_self]
  have h4 : l * l - l = 0 := (smul_eq_zero.mp h3).resolve_right hne
  have h5 : l * (l - 1) = 0 := by rw [← h4]; ring
  rcases mul_eq_zero.mp h5 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)
end Gleason
