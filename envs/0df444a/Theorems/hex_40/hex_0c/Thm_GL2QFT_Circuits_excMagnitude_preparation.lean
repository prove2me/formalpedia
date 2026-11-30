-- Prove2me | Theorems.hex_40.hex_0c.Thm_GL2QFT_Circuits_excMagnitude_preparation
-- name    : GL2QFT.Circuits.excMagnitude_preparation
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:09:29.201733+00:00
-- url     : https://prove2.me/theorems/400c0025-87f1-57fb-8b21-ff354fa315cf
-- title:
--   Coherent preparation of the unsigned exceptional packet
-- statement:
--   Prepare the explicit nonnegative exceptional amplitudes coherently in the central character. For a selected root the packet has one determinant row, up to two Steinberg rows, and constant magnitudes over the contributing principal-series and cuspidal labels. Empty slots prepare a state orthogonal to the physical register. The circuit must be polynomially uniform with a unitary completion on its logical workspace.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional target columns and prepare–reflect–unprepare. The closed-form reduction additionally applies the trace-fibre argument for multiplicative characters of a quadratic extension that restrict trivially to the base field, building on dmitry’s proved GL2QFT.Supplement.theorem_6_27.

import Definitions.hex_91.hex_45.Def_GL2QFT_Circuits_ExceptionalSpectrum

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix

theorem GL2QFT.Circuits.excMagnitude_preparation (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab),
        (F D γ)ᴴ * F D γ = 1 ∧ F D γ * (F D γ)ᴴ = 1) ∧
      ∀ D : FieldData, 2 < D.q → PreparesWeight D c b (F D) := by sorry
