-- Prove2me | Theorems.hex_3f.hex_fb.Thm_GL2QFT_Circuits_excNormal_preparation
-- name    : GL2QFT.Circuits.excNormal_preparation
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T02:56:27.329229+00:00
-- url     : https://prove2.me/theorems/3ffb4002-ad11-563f-b73f-9343100beef9
-- title:
--   Coherent preparation of a selected exceptional normal
-- statement:
--   For each of the two carry slots, construct one polynomially uniform family of unitaries controlled by the central character. On a clean suffix and a valid root, it prepares the specified superposition of the exceptional target column and its determinant label. On a clean suffix in an empty slot, the output is orthogonal to the physical data, which can be implemented with a validity flag. The workspace allowance admits any fixed polynomial in the field label width. Uniform approximation is required on the full ambient logical register, allowing the preparer to be applied coherently in reverse.
-- source:
--   C. Bruinsma et al., Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B (v1 Lemmas 6.31–6.32 and Figure 10). The Boolean marking circuit uses reversible prefix tests and the standard exact Clifford+T implementation of Toffoli.

import Definitions.hex_38.hex_55.Def_GL2QFT_Circuits_ExceptionalPreparation

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix

theorem GL2QFT.Circuits.excNormal_preparation (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab),
        (F D γ)ᴴ * F D γ = 1 ∧ F D γ * (F D γ)ᴴ = 1) ∧
      ∀ D : FieldData, 2 < D.q → PreparesNormal D c b (F D) := by sorry
