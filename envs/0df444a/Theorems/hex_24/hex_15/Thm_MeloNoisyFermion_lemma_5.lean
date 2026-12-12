-- Prove2me | Theorems.hex_24.hex_15.Thm_MeloNoisyFermion_lemma_5
-- name    : MeloNoisyFermion.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:43.352495+00:00
-- url     : https://prove2.me/theorems/24152646-4899-5559-a1d3-98d1aa775f20
-- title:
--   Lemma 5 (corrected: "$\ge0$" restored on $T(Z)$) — a Hermitian $Z$ is PSD iff $T(Z)=\begin{pmatrix}\mathrm{Re}Z&-\mathrm{Im}Z\\\mathrm{Im}Z&\mathrm{Re}Z\end{pmatrix}$ is PSD
-- statement:
--   Let $Z=Z^\dagger\in\mathbb C^{d\times d}$. Then $Z\ge0$ if and only if the real $2d\times2d$ matrix
--   $$T(Z)=\begin{pmatrix}\operatorname{Re}Z&-\operatorname{Im}Z\\\operatorname{Im}Z&\operatorname{Re}Z\end{pmatrix}$$
--   is positive semidefinite.
--
--   Differences from the source:
--   - correction: "Z ≥ 0 iff T(Z) = (Re(Z) −Im(Z); Im(Z) Re(Z))." (no condition on T(Z), p. 19) → Z.PosSemidef ↔ T(Z).PosSemidef; reason: typo: as printed the right side is a definition, not a condition; the proof shows Z and T(Z) have the same eigenvalues, i.e. the intended claim is T(Z) ≥ 0, which is how it is used for the SDP (B.8)
--   - encoding: Z ∈ C^{d×d}, Re(Z), Im(Z) → Matrix (Fin d) (Fin d) ℂ with entrywise Z.map Complex.re, Z.map Complex.im, and Matrix.fromBlocks; reason: Lean convention; same matrices
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Lemma 5, p. 19

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion


/-- **Lemma 5** (arXiv:1208.5334v3, p. 19), with the missing `≥ 0` restored: a Hermitian
`Z ∈ ℂ^{d×d}` is positive semidefinite iff the real `2d × 2d` matrix
`T(Z) = [[Re Z, −Im Z], [Im Z, Re Z]]` is positive semidefinite. -/
theorem lemma_5 (d : ℕ) (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : Z.IsHermitian) :
    Z.PosSemidef ↔
      (Matrix.fromBlocks (Z.map Complex.re) (-(Z.map Complex.im)) (Z.map Complex.im)
        (Z.map Complex.re)).PosSemidef := by sorry

end MeloNoisyFermion
