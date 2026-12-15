-- Prove2me | Theorems.hex_33.hex_f5.Thm_GottesmanChuang_densityProb_hadamardConj_le
-- name    : GottesmanChuang.densityProb_hadamardConj_le
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:09:33.169875+00:00
-- url     : https://prove2.me/theorems/33f5b576-84c3-5268-8c6d-afbd5558d423
-- title:
--   Gottesman-Chuang Appendix A: the per-outcome bound for a Hadamard-rotated state
-- statement:
--   **Gottesman–Chuang, Appendix A, the per-outcome bound.** Let $\sigma$ be a state of $n$ qubits whose
--   computational-basis support lies in a set $S$ of strings — that is, $\langle x|\sigma|x\rangle = 0$
--   for $x \notin S$. Then every outcome of measuring $H^{\otimes n}\sigma H^{\otimes n}$ in the
--   computational basis has probability at most
--
--   $$\langle z| H^{\otimes n} \sigma H^{\otimes n} |z\rangle \;\le\; \frac{|S|}{2^{n}} .$$
--
--   A state built from few basis strings cannot concentrate in the complementary basis: spreading over
--   $|S|$ terms, each of amplitude $2^{-n/2}$ against any fixed $z$, caps every rotated probability at
--   $|S|/2^n$. For $|S| \ll 2^n$ every single outcome is exponentially unlikely, which is the engine of
--   the Gottesman–Chuang weight-concentration lemma and, through it, of the GLLP complementary-coin
--   argument.
--
--   **Formalization Note** `densityProb` is the diagonal entry in the computational basis and
--   `hadamardN n` is the $n$-fold Hadamard transform; the support hypothesis is stated on the diagonal
--   only, which suffices because positive semidefiniteness propagates it to the whole row. The bound is
--   exact, not asymptotic.
-- source:
--   arXiv:quant-ph/0105032v2 (Gottesman and Chuang, 'Quantum Digital Signatures'), Appendix A, Lemma 1 and eq. (1)-(2), with the paper's asymptotic estimates discharged. Cited by arXiv:quant-ph/0212066v3 (GLLP), Section VII, for the probability-one pure-state case of its Lemma 1. Stated for the literal Hadamard rotation and for mixed states; see the submission explanation for both differences from the source.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace GottesmanChuang

theorem densityProb_hadamardConj_le (n : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ)
    (hσ : IsDensityMatrix σ) (S : Finset (Qubits n))
    (hsupp : ∀ x ∉ S, (σ x x).re = 0) (z : Qubits n) :
    densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z ≤ (S.card : ℝ) / 2 ^ n := by sorry

end GottesmanChuang
