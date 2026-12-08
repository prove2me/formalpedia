-- Prove2me | Theorems.hex_20.hex_55.Thm_HamSimLCU_lemma_4
-- name    : HamSimLCU.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:23.511536+00:00
-- url     : https://prove2.me/theorems/2055065b-9279-53c5-a06a-220ca927cfe9
-- title:
--   Lemma 4 (corrected: coefficients solving (19)) — $\|M_{k,\chi}(\lambda)-U(\lambda)\|\in O(\lambda^{2(k+\chi)+1})$
-- statement:
--   Let $k\ge0$ and $\chi\ge1$, and let $\gamma$ satisfy Definition 1 ($e^{\gamma(k+1)}=L$ a natural number, $L>k$). Let $H_1,\dots,H_m$ be Hermitian. Let $S$ be a symmetric product formula, $S(\lambda)S(-\lambda)=1$, with $\|S(\lambda)-U(\lambda)\|=O(\lambda^{2\chi+1})$. Then with the nodes $\ell_q$ of (16) and the coefficients $C^{(\chi)}_q$ solving the order conditions (19),
--   $$\Big\|\sum_qC^{(\chi)}_qS(\lambda/\ell_q)^{\ell_q}-U(\lambda)\Big\|\le c|\lambda|^{2(k+\chi)+1}\quad(|\lambda|<\lambda_0)$$
--   for some $c,\lambda_0>0$.
--
--   Differences from the source:
--   - correction: M_{k,χ} with the coefficients (17) of Definition 1 → the coefficients solving (19), C^{(χ)}_q = w_q/∑_p w_p with w_q = ℓ_q^{2χ}/∏_{j≠q}(ℓ_q^{−2} − ℓ_j^{−2}), which equal (17) for χ = 1; reason: the printed lemma is false for χ ≥ 2: H_1 = X, H_2 = Z, k = 1, χ = 2 (Suzuki S_2), ℓ_2 = 3, C = (−1/8, 9/8): ‖M_{1,2}(λ) − U(λ)‖/λ⁵ → 0.0016109 at λ = 10^{−3}, 10^{−5}, 10^{−7} (order 5, not 7); the proof's own sufficient condition is (19), which (17) solves only for χ = 1 (p. 6 claims the entries of (13) solve (19) for all χ); excluded cases: none for χ = 1, the coefficients (17) for χ ≥ 2
--   - encoding: γ with e^{γ(k+1)} an integer (Definition 1); the ℓ_q distinct natural numbers (p. 4) → Def1Param k γ L: e^{γ(k+1)} = L ∈ ℕ and k < L; reason: L ∈ {1,…,k} makes (17) and (19) divide by zero; only undefined cases are excluded
--   - reading: a symmetric product formula approximation S_χ obeying ‖S_χ(λ) − U(λ)‖ ∈ O(λ^{2χ+1}) → a gate list g with S(λ)S(−λ) = 1 for all real λ and ‖S(λ) − U(λ)‖ ≤ c|λ|^{2χ+1} for |λ| < λ₀; reason: 'symmetric' is time symmetry, as in Blanes–Casas–Ros [19]
--   - reading: for λ ≪ 1, ‖M − U‖ ∈ O(λ^{2(k+χ)+1}) → ∃ c, λ₀ > 0, ∀ |λ| < λ₀, ‖M(λ) − U(λ)‖ ≤ c|λ|^{2(k+χ)+1}; reason: big-O as λ → 0
--   - generalization: H_j in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 4, p. 5 (Definition 1, p. 5; Eq. (19), p. 6)

import Mathlib
import Definitions.hex_85.hex_45.Def_HamSimLCU_MultiProduct

/-!
# Lemma 4 (arXiv:1202.5822v1, p. 5), corrected

For the nodes `ℓ_q` of Definition 1 and any symmetric product formula `S_χ` with
`‖S_χ(λ) − U(λ)‖ ∈ O(λ^{2χ+1})`, the multi-product formula `∑_q C_q S_χ(λ/ℓ_q)^{ℓ_q}` with the
coefficients `C_q` solving the order conditions (19) satisfies
`‖M_{k,χ}(λ) − U(λ)‖ ∈ O(λ^{2(k+χ)+1})` as `λ → 0`.

The printed lemma uses the coefficients (17), which solve (19) only for `χ = 1`; for `χ ≥ 2` it is
false (`H = X + Z`, `k = 1`, `χ = 2`, `ℓ_2 = 3`: the error is of order `λ⁵`, not `λ⁷`). The
corrected coefficients coincide with (17) for `χ = 1`.
-/

namespace HamSimLCU

open Matrix

theorem lemma_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (m k χ : ℕ) (hχ : 1 ≤ χ) (γ : ℝ) (L : ℕ)
    (hL : Def1Param k γ L) (H : Fin m → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (g : List (Fin m × ℝ)) (hsym : IsSymmetricPF H g) (hord : HasOrder H g χ) :
    ∃ c lam0 : ℝ, 0 < c ∧ 0 < lam0 ∧ ∀ lam : ℝ, |lam| < lam0 →
      SparseHamSim.opNorm
          (mpf (pfOp H g) (nodes k L) (coeffCorr χ (nodes k L)) lam - evolU H lam) ≤
        c * |lam| ^ (2 * (k + χ) + 1) := by sorry

end HamSimLCU
