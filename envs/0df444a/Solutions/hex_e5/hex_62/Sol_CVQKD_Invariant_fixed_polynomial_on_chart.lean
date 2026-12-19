-- Prove2me | solution 1 for CVQKD.Invariant.fixed_polynomial_on_chart
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:53.023468+00:00
-- url     : https://prove2.me/submissions/b76efa05-740d-457b-af2e-f996ad549fac

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_33.hex_bc.Def_CVQKD_Invariant_OrbitChart
import Theorems.hex_5e.hex_7a.Thm_CVQKD_Invariant_block_orbit_section
import Theorems.hex_d0.hex_31.Thm_CVQKD_Invariant_eval_glSubstitution
import Theorems.hex_cc.hex_8f.Thm_CVQKD_Invariant_fixed_polynomial_GL

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

/-- Orbit representative on a nonempty polynomial chart. Both determinants
are required only here; extension to all configurations is a separate identity. -/
private theorem orbit_on_chart (n : ℕ) (hn : 2 ≤ n) (C D : Columns n)
    (ha : IsUnit (topChart n hn C)) (hM : IsUnit (C.transpose * D)) :
    ∃ h : GeneralLinearModes n,
      (h : Matrix (Fin n) (Fin n) ℂ) * canonicalColumns n = C ∧
      (h : Matrix (Fin n) (Fin n) ℂ).transpose * D =
        canonicalColumns n * (C.transpose * D) := by
  let e := rowSplit n hn
  let C' := C.submatrix e id
  let D' := D.submatrix e id
  let a := ha.unit
  let M := hM.unit
  have hCa : C'.toRows₁ = (a : Matrix (Fin 2) (Fin 2) ℂ) := ha.unit_spec.symm
  have hcontract : C'.transpose * D' = C.transpose * D := by
    simpa only [C', D', transpose_submatrix, submatrix_id_id] using
      submatrix_mul_equiv C.transpose D id e id
  have hm : (a : Matrix (Fin 2) (Fin 2) ℂ).transpose * D'.toRows₁ +
      C'.toRows₂.transpose * D'.toRows₂ = M := by
    rw [← hCa]
    have h := hcontract
    conv_lhs at h => rw [← fromRows_toRows C', ← fromRows_toRows D', transpose_fromRows,
      fromCols_mul_fromRows]
    exact h.trans hM.unit_spec.symm
  obtain ⟨h, hC, hD⟩ := block_orbit_section (n - 2) a D'.toRows₁ C'.toRows₂ D'.toRows₂ M hm
  let h' : GeneralLinearModes n := Units.map (reindexRingEquiv ℂ e).toMonoidHom h
  refine ⟨h', ?_, ?_⟩
  · apply (Matrix.reindex e.symm (Equiv.refl (Fin 2))).injective
    change ((h' : Matrix (Fin n) (Fin n) ℂ) * canonicalColumns n).submatrix e id = C'
    rw [Matrix.submatrix_mul _ _ e e id e.bijective, canonicalColumns_split n hn]
    have hh : (h' : Matrix (Fin n) (Fin n) ℂ).submatrix e e = h := by
      ext i j
      simp [h', Matrix.reindexRingEquiv, Matrix.reindexAddEquiv, Matrix.reindex_apply]
    rw [hh, hC, ← hCa, fromRows_toRows]
  · apply (Matrix.reindex e.symm (Equiv.refl (Fin 2))).injective
    change ((h' : Matrix (Fin n) (Fin n) ℂ).transpose * D).submatrix e id =
      (canonicalColumns n * (C.transpose * D)).submatrix e id
    rw [Matrix.submatrix_mul _ _ e e id e.bijective, ← transpose_submatrix]
    have hh : (h' : Matrix (Fin n) (Fin n) ℂ).submatrix e e = h := by
      ext i j
      simp [h', Matrix.reindexRingEquiv, Matrix.reindexAddEquiv, Matrix.reindex_apply]
    rw [hh]
    change (h : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) ℂ).transpose * D' = _
    rw [← fromRows_toRows D', hD, hM.unit_spec]
    rw [Matrix.submatrix_mul _ _ e (Equiv.refl _) id (Equiv.refl _).bijective]
    simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
    rw [canonicalColumns_split n hn]
    simp [fromRows_mul]
end CVQKD.Invariant
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

theorem solution (n : ℕ) (hn : 2 ≤ n)
    (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (C D : Columns n) (ha : IsUnit (topChart n hn C)) (hM : IsUnit (C.transpose * D)) :
    eval (configuration n C D) p =
      eval (configuration n (canonicalColumns n) (canonicalColumns n * (C.transpose * D))) p := by
  obtain ⟨h, hc, hd⟩ := orbit_on_chart n hn C D ha hM
  have hD : (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose *
      (canonicalColumns n * (C.transpose * D)) = D := by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.transpose_mul]
    simp
  have hinv := congrArg
    (eval (configuration n (canonicalColumns n) (canonicalColumns n * (C.transpose * D))))
    (fixed_polynomial_GL n p hp (transposeUnit n h))
  rw [eval_glSubstitution] at hinv
  have hgInv : (↑(transposeUnit n h)⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose := rfl
  rw [hgInv, hD] at hinv
  simpa only [transposeUnit, Matrix.transpose_transpose, hc] using hinv
