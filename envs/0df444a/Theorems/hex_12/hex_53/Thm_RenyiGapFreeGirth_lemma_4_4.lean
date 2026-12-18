-- Prove2me | Theorems.hex_12.hex_53.Thm_RenyiGapFreeGirth_lemma_4_4
-- name    : RenyiGapFreeGirth.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:35.432124+00:00
-- url     : https://prove2.me/theorems/1253aee7-8028-5a09-9bd8-1ff9f2b8421a
-- title:
--   Lemma 4.4 (Average filter loss and Bell distance): $\frac12\|Z_F-Z_0\|_1\le(D+1)\tau_n(I_n-F^2)$
-- statement:
--   For any real orthogonal branch tuple $(W_s)_{s\le D}$ in $O(n)$ and any real symmetric $F\in M_n(\mathbb R)$ with $0\preceq F\preceq I_n$, the Bell outputs $Z_F=\Phi_F^{\otimes2}(\Omega_n)$ and $Z_0=\Phi_0^{\otimes2}(\Omega_n)$ of the channel form (2) satisfy $\frac12\|Z_F-Z_0\|_1\le(D+1)\tau_n(I_n-F^2)$ (70).
--
--   Differences from the source:
--   - encoding: branch labels 1 ≤ s ≤ D → any finite index type κ with D = card κ; reason: relabelling of the output basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 4.4, p. 17

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 4.4 (Average filter loss and Bell distance)**, arXiv:2610.06533v1, p. 17.
For any real orthogonal branch tuple `(W_s)_{s ≤ D}` and any real symmetric `F ∈ M_n(ℝ)` with
`0 ⪯ F ⪯ Iₙ`, `(1/2)‖Z_F − Z₀‖₁ ≤ (D + 1) τₙ(Iₙ − F²)` (70). -/
theorem lemma_4_4 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : κ → Matrix ι ι ℝ) (hW : ∀ s, W s ∈ Matrix.orthogonalGroup ι ℝ)
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef) :
    traceNorm (Zout W F - Zout W 1) / 2 ≤ ((Fintype.card κ : ℝ) + 1) * ntr (1 - F * F) := by sorry

end RenyiGapFreeGirth
