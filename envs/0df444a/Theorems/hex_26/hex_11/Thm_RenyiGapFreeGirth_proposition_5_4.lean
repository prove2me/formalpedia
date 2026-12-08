-- Prove2me | Theorems.hex_26.hex_11.Thm_RenyiGapFreeGirth_proposition_5_4
-- name    : RenyiGapFreeGirth.proposition_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:39.309761+00:00
-- url     : https://prove2.me/theorems/261110ea-5029-539c-9b32-40de62457153
-- title:
--   Proposition 5.4 (Exact finite moments) for both tensor-leg constructions
-- statement:
--   Let $m\ge2$ and let $\pi:G\to O(n)$ be either finite-dimensional representation of Section 5.3: the main construction (103) ($\gamma=8$, $k=2048$, every $r\ge1$, legs $\mathbb C^{q_{3m}}$, generators $U_j$) or the smaller one ($r=1$, $\gamma=2$, $k=64$, legs $\mathbb C^{q_m}$, generators $\tilde U_j$). If $x\in G$ has $|x_{\alpha,\beta}|\le4m$ on every tensor leg, then $\tau_n(\pi(x))=\tau_G(\lambda_G(x))=1_{\{x=e\}}$ (106); in particular the four-letter condition (62) holds. Moreover, for every $A\in\mathcal A_D$ and $z\in\mathbb C^D$, $\tau_n(T_A^j)=\tau_G((T^f_A)^j)$ for $0\le j\le2m$, and $\tau_n((L_z^*L_z)^m)=\tau_G(((L^f_z)^*L^f_z)^m)$ (107).
--
--   Differences from the source:
--   - encoding: the representation π(w) (27), (103) → evaluation of the reduced word of w at the generator matrices (inverse letters by matrix inverse); reason: the value of the unique extension of g_i ↦ P_i at w
--   - encoding: τ_G(λ_G(x)) and τ_G of group-algebra elements → coefficient of e in MonoidAlgebra ℂ G; reason: equals the regular trace ⟨e_e, T e_e⟩
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 5.4, p. 27

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 5.4 (Exact finite moments)**, arXiv:2610.06533v1, p. 27.
Let `m ≥ 2` and let `π : G → O(n)` be either of the finite-dimensional representations of
Section 5.3: the main construction (103) (`γ = 8`, `k = 2048`, any `r ≥ 1`, legs `V_{3m}`) or the
smaller construction (`r = 1`, `γ = 2`, `k = 64`, legs `V_m`). If `|x_{α,β}| ≤ 4m` on every tensor
leg, then `τₙ(π(x)) = τ_G(λ_G(x)) = 1{x = e}` (106); in particular (62) holds. Moreover, for every
`A ∈ A_D` and `z ∈ ℂ^D`, `τₙ(T_A^j) = τ_G((T^f_A)^j)` for `0 ≤ j ≤ 2m` and
`τₙ((L_z^*L_z)^m) = τ_G(((L^f_z)^*L^f_z)^m)` (107). -/
theorem proposition_5_4 (m : ℕ) (hm : 2 ≤ m) :
    (∀ r : ℕ, 1 ≤ r →
      (∀ x : G 2048 8 r, (∀ l, (x l).norm ≤ 4 * m) →
          ntr (piMain m r x) = if x = 1 then 1 else 0) ∧
      FourLetter (piMain m r) ∧
      (∀ A : Matrix (Br 2048 8 r) (Br 2048 8 r) ℂ, InAD A → ∀ j ≤ 2 * m,
          ntr (testT (WMain m r) A ^ j) = tauG (freeT A ^ j)) ∧
      (∀ z : Br 2048 8 r → ℂ,
          ntr (((testL (WMain m r) z)ᴴ * testL (WMain m r) z) ^ m) =
            tauG ((freeLstar z * freeL z) ^ m))) ∧
    ((∀ x : G 64 2 1, (∀ l, (x l).norm ≤ 4 * m) →
          ntr (piVN m x) = if x = 1 then 1 else 0) ∧
      FourLetter (piVN m) ∧
      (∀ A : Matrix (Br 64 2 1) (Br 64 2 1) ℂ, InAD A → ∀ j ≤ 2 * m,
          ntr (testT (WVN m) A ^ j) = tauG (freeT A ^ j)) ∧
      (∀ z : Br 64 2 1 → ℂ,
          ntr (((testL (WVN m) z)ᴴ * testL (WVN m) z) ^ m) =
            tauG ((freeLstar z * freeL z) ^ m))) := by sorry

end RenyiGapFreeGirth
