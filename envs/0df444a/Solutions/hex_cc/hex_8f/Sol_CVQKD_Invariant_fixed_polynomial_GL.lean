-- Prove2me | solution 1 for CVQKD.Invariant.fixed_polynomial_GL
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:37.292481+00:00
-- url     : https://prove2.me/submissions/ef574198-bd2b-428b-aecf-edd17b2b0c63

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Theorems.hex_51.hex_08.Thm_CVQKD_Invariant_fixed_polynomial_complex_diagonal
import Theorems.hex_29.hex_c3.Thm_CVQKD_Invariant_unitary_diagonal_factorization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem solution (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (g : GeneralLinearModes n) : glSubstitution n g p = p := by
  obtain ⟨U, V, s, hs, hA⟩ := unitary_diagonal_factorization (g : Matrix (Fin n) (Fin n) ℂ) g.isUnit
  have hz (i : Fin n) : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i).ne'
  let D := diagonalUnit n (fun i => (s i : ℂ)) hz
  have hfactor : g = Unitary.toUnits U * D * Unitary.toUnits V := Units.ext hA
  rw [hfactor, glSubstitution_mul, glSubstitution_mul, AlgHom.comp_apply, AlgHom.comp_apply]
  simp only [glSubstitution_unitary, hp]
  have hD : glSubstitution n D p = p := by
    exact (AlgHom.congr_fun (glSubstitution_diagonal n (fun i => (s i : ℂ)) hz) p).trans
      (fixed_polynomial_complex_diagonal n p hp (fun i => (s i : ℂ)) hz)
  rw [hD, hp]
