-- Prove2me | Theorems.hex_42.hex_85.Thm_RandQLDPCGV_proposition_4_4
-- name    : RandQLDPCGV.proposition_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:07.133675+00:00
-- url     : https://prove2.me/theorems/4285aa88-f863-51bd-b48c-34a2d098ace0
-- title:
--   Proposition 4.4 — distance of the random concatenated code
-- statement:
--   Let $m\le n_{\rm inn}$, let $L_{\rm out}\le\mathbb F_p^{2mn}$ be an isotropic outer code with ($q$-ary) distance $d_{\rm out}$, and write $A_w=A_w(L_{\rm out}^{\perp_{\rm sym}}\setminus L_{\rm out})$ and $\theta=p^{-(n_{\rm inn}+m)}/(1-p^{-2n_{\rm inn}})$. Under Random Model 2, for every integer $h\ge0$,
--   $$\Pr[d(L_{\rm con})\le h]\le\sum_{w=d_{\rm out}}^nA_w\,\theta^w\,(p^2)^{wn_{\rm inn}\tilde H_{p^2}(h/(wn_{\rm inn}))}.$$
--   If moreover $L_{\rm out}$ is $\eta$-degenerate below $d_0\le d_{\rm out}$, then for every integer $h\ge0$,
--   $$\Pr[d(L_{\rm con})\le h]\le|L_{\rm out}|^\eta\sum_{w=d_0}^n\binom nw(p^{2m})^{w-d_0+1}\theta^w(p^2)^{wn_{\rm inn}\tilde H_{p^2}(h/(wn_{\rm inn}))}.$$
--
--   These union bounds are the quantitative core of Theorem 4.5.
--
--   Differences from the source:
--   - generalization: L_out an [[n, k, d_out]]_q stabilizer code (dim L_out = m(n − k)) → any isotropic L_out ⩽ F_p^{2mn}; reason: the dimension of L_out is not used; every [[n, k]]_q code is isotropic, so the statement specializes to the printed one
--   - reading: A_w and |L| (unqualified) → A_w = A_w(L_out^⊥ \ L_out), |L| = |L_out|; reason: as in the proof of Theorem 4.5 (PDF 20)
--   - reading: H_q(0), H̃_q above 1 → H_q(0) = 0, H̃_q(t) = 1 for every t ≥ 1 − 1/q; reason: h = 0 and large h are allowed
--   - encoding: sum from w = d_out (possibly ∞) → sum over w ∈ {0..n} with d_out ≤ w (empty if d_out = ∞); reason: Lean convention; same instances
--   - reading: dimension n_inn − m → hypothesis m ≤ n_inn; reason: a dimension is nonnegative
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
--   - encoding: distance d (a minimum, undefined when L^⊥ = L) → d ∈ ℕ∞ with d = ∞ when L^⊥ = L; "distance at least x" as: every v ∈ L^⊥ \ L has weight ≥ x; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Proposition 4.4, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Proposition 4.4 (arXiv:2610.02648v1, p. 18): under Random Model 2, for every integer `h ≥ 0`,
`Pr[d(L_con) ≤ h] ≤ ∑_{w=d_out}^n A_w (p^{−(n_inn+m)}/(1 − p^{−2n_inn}))^w (p²)^{w n_inn H̃_{p²}(h/(w n_inn))}`
with `A_w = A_w(L_out^{⊥sym} \ L_out)`; and if `L_out` is `η`-degenerate below `d₀ ≤ d`, then
`Pr[d(L_con) ≤ h] ≤ |L_out|^η ∑_{w=d₀}^n C(n,w) (p^{2m})^{w−d₀+1} (⋯)^w (p²)^{w n_inn H̃_{p²}(h/(w n_inn))}`. -/
theorem proposition_4_4 {p : ℕ} [Fact p.Prime] {n m ninn : ℕ} (hm : m ≤ ninn)
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout) (h : ℕ) :
    unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
        (fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)) ≤
      ∑ w ∈ (Finset.range (n + 1)).filter (fun w : ℕ => codeDist wtBlk Lout ≤ (w : ℕ∞)),
        (countWt (logicals Lout) w : ℝ) *
          ((p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)))) ^ w *
          ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) ∧
    ∀ (d₀ : ℕ) (η : ℝ), IsDegenerateBelow Lout d₀ η →
      unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
          (fun Ψ => codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)) ≤
        (Nat.card Lout : ℝ) ^ η * ∑ w ∈ Finset.Icc d₀ n,
          (n.choose w : ℝ) * ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) *
          ((p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)))) ^ w *
          ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) := by sorry

end RandQLDPCGV
