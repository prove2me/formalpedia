-- Prove2me | Theorems.hex_0e.hex_04.Thm_TrotterError_proposition_D_4
-- name    : TrotterError.proposition_D_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:47.739655+00:00
-- url     : https://prove2.me/theorems/0e0463c6-b154-5c27-859b-b438ece8125d
-- title:
--   Proposition D.4 — [T,W], [U,W], [V,W] have q, q, q+1 layers and coefficient 1-norms ≤ 2qn‖t‖_∞‖w‖₁, 2q‖u‖_∞‖w‖₁, 4qn‖v‖_∞‖w‖₁
-- statement:
--   Let $A_1,\dots,A_n$ satisfy the CAR, $T=\sum_{j,k}t_{jk}A_j^\dagger A_k$, $U=\sum_ju_jN_j$, $V=\sum_{j,k}v_{jk}N_jN_k$ with arbitrary complex coefficients, and let $W=\sum_ww_w\cdot w$ be a second-quantized operator with $q$ layers. Then (1) $[T,W]$ is the operator of a formal sum $\tilde W$ with $q$ layers and $\|\tilde w\|_1\le2qn\|\vec t\|_\infty\|\vec w\|_1$; (2) $[U,W]$ of one with $q$ layers and $\|\tilde w\|_1\le2q\|\vec u\|_\infty\|\vec w\|_1$; (3) $[V,W]$ of one with $q+1$ layers and $\|\tilde w\|_1\le4qn\|\vec v\|_\infty\|\vec w\|_1$.
--
--   Differences from the source:
--   - generalization: T, U, V of the plane-wave electronic-structure Hamiltonian (57)/(192) → any CAR family and arbitrary complex coefficient arrays t, u, v; reason: (57) is one instance; the proof uses only Lemma D.3 and the triangle inequality, never the values of the coefficients
--   - reading: W̃ = [T, W] is an operator with q layers and ‖w̃‖₁ ≤ … → there exists a formal sum W̃ with at most q (resp. q + 1) letters per word, evaluating to the commutator, with that coefficient 1-norm; reason: the layer count and ‖w̃‖₁ are properties of the representation (198) the proof constructs, not of the operator alone
--   - encoding: coefficient vector w over words (198) → a finitely supported function `List (Letter n) →₀ ℂ`; ‖t‖_∞ = max_{j,k}|t_jk|; reason: same objects
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Proposition D.4, p. 56

import Definitions.hex_25.hex_ea.Def_TrotterError_CAR

namespace TrotterError

/-- **Proposition D.4**, arXiv:1912.08854v3, p. 56. Let `A_1, …, A_n` be fermionic annihilation
operators, `T = Σ_{j,k} t_{jk} A_j†A_k`, `U = Σ_j u_j N_j`, `V = Σ_{j,k} v_{jk} N_j N_k` (193), and
let `W = Σ w_word · word` be a second-quantized operator with `q` layers (198) (every word a
product of at most `q` letters `A_j†A_k` or `N_l`). Then
1. `W̃ = [T, W]` is an operator with `q` layers and `‖w̃‖₁ ≤ 2qn ‖t‖_∞ ‖w‖₁`;
2. `W̃ = [U, W]` is an operator with `q` layers and `‖w̃‖₁ ≤ 2q ‖u‖_∞ ‖w‖₁`;
3. `W̃ = [V, W]` is an operator with `q + 1` layers and `‖w̃‖₁ ≤ 4qn ‖v‖_∞ ‖w‖₁`;
i.e. each commutator has a representation `W̃` of that form with those bounds. -/
theorem proposition_D_4 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (A : Fin n → Op ι)
    (hA : IsCAR A) (t : Fin n → Fin n → ℂ) (u : Fin n → ℂ) (v : Fin n → Fin n → ℂ) (q : ℕ)
    (W : SQOp n) (hW : W.HasLayers q) :
    (∃ W' : SQOp n, W'.HasLayers q ∧ W'.eval A = comm (kinT A t) (W.eval A) ∧
        W'.norm1 ≤ 2 * q * n * maxNorm2 t * W.norm1) ∧
      (∃ W' : SQOp n, W'.HasLayers q ∧ W'.eval A = comm (potU A u) (W.eval A) ∧
        W'.norm1 ≤ 2 * q * maxNorm1 u * W.norm1) ∧
      (∃ W' : SQOp n, W'.HasLayers (q + 1) ∧ W'.eval A = comm (potV A v) (W.eval A) ∧
        W'.norm1 ≤ 4 * q * n * maxNorm2 v * W.norm1) := by sorry

end TrotterError
