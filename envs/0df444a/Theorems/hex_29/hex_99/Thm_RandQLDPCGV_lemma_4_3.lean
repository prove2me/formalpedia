-- Prove2me | Theorems.hex_29.hex_99.Thm_RandQLDPCGV_lemma_4_3
-- name    : RandQLDPCGV.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:07.282192+00:00
-- url     : https://prove2.me/theorems/2999ab77-6a96-5889-8d0a-e2c271e9e8e7
-- title:
--   Lemma 4.3 — single vector bound
-- statement:
--   Let $m\le n_{\rm inn}$, let $L_{\rm out}\le\mathbb F_p^{2mn}$ be isotropic, and fix $y\in L_{\rm out}^{\perp_{\rm sym}}\setminus L_{\rm out}$ with $\mathrm{wt}_q(y)=w$. Under Random Model 2, for every integer $h\ge0$,
--   $$\Pr_{\Phi,L_{\rm inn}}\big[\|\Phi(y)\|_{L_{\rm inn}}\le h\big]\le\Big(\frac{p^{-(n_{\rm inn}+m)}}{1-p^{-2n_{\rm inn}}}\Big)^{w}(p^2)^{wn_{\rm inn}\tilde H_{p^2}(h/(wn_{\rm inn}))}.$$
--
--   The bound is the union-bound term for a single outer logical vector in the distance analysis of Random Model 2.
--
--   Differences from the source:
--   - generalization: L_out an [[n, k, d_out]]_q stabilizer code (dim L_out = m(n − k)) → any isotropic L_out ⩽ F_p^{2mn}; reason: the dimension of L_out is not used; every [[n, k]]_q code is isotropic, so the statement specializes to the printed one
--   - reading: H_q on (0, 1) with 0 log 0 := 0; H̃_q(t) = 1 for t ≥ 1 − 1/q → H_q(0) = 0 and H̃_q(t) = 1 for every t ≥ 1 − 1/q, including t > 1; reason: h = 0 and h > w n_inn are allowed by "every integer h ≥ 0"
--   - reading: dimension n_inn − m of the inner codes → hypothesis m ≤ n_inn; reason: a dimension is nonnegative
--   - encoding: Random Model 2 → uniform inner encodings (L_i, φ_i), independent over i; reason: same law of the cosets φ_i(y_i) + L_i (Lemma 4.1)
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Lemma 4.3, p. 17 (PDF 19)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Lemma 4.3 (arXiv:2610.02648v1, p. 17): under Random Model 2, for `y ∈ L_out^{⊥sym} \ L_out` with
`wt_q(y) = w` and every integer `h ≥ 0`,
`Pr[‖Φ(y)‖_{L_inn} ≤ h] ≤ (p^{−(n_inn+m)}/(1 − p^{−2n_inn}))^w (p²)^{w n_inn H̃_{p²}(h/(w n_inn))}`. -/
theorem lemma_4_3 {p : ℕ} [Fact p.Prime] {n m ninn : ℕ} (hm : m ≤ ninn)
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout)
    (y : QV p (Fin n × Fin m)) (hy : y ∈ logicals Lout) (w : ℕ) (hw : wtBlk y = w) (h : ℕ) :
    unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
        (fun Ψ => cosetWt wt (model2Inner Ψ) (model2Phi Ψ y) ≤ h) ≤
      ((p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)))) ^ w *
        ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) := by sorry

end RandQLDPCGV
