-- Prove2me | Theorems.hex_20.hex_f1.Thm_QuantumOnePCA369_PauliPCA_lemma37_log_simplification
-- name    : QuantumOnePCA369.PauliPCA.lemma37_log_simplification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:13.710881+00:00
-- url     : https://prove2.me/theorems/20f144bd-8ba3-533d-a3c0-456de79dc9f5
-- title:
--   $\log(16k4^\ell/(p^2\delta))\le6(\ell+1)\log(k/(p\delta))$
-- statement:
--   Let $k\ge1$, $0<p\le\tfrac12$, $0<\delta\le1$ and $\ell\in\mathbb N$. Then
--
--   $$\log\Big(\frac{8\cdot2^\ell}{p^2}\cdot\frac{2k\cdot2^\ell}{\delta}\Big)\le6(\ell+1)\log\frac{k}{p\delta}.$$
--
--   This is the logarithmic simplification in the proof of Lemma 3.7 (Algorithm 3, layer $\ell$ with mass threshold $p=p_\ell$). Lepskii's method (Lemma 3.2) is run with a union bound over the $2^\ell$ blocks and the $\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$ thresholds, which produces the logarithm on the left once the window ratio is bounded by $\beta^2_{\max}/\beta^2_{\min}\le 8\cdot2^\ell/p^2$ (`variance_window_ratio`). The lemma makes the paper's "$\lesssim k(\ell+1)\log(k/p_\ell\delta)/M$" explicit, with absolute constant $6$.
--
--   **Formalization Note** The paper takes $k$ larger than an absolute constant. Here $k\ge1$ suffices, and $p\le1/2$ guarantees $\log(k/(p\delta))\ge\log2>0$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.7 (pp. 11–12): "$\|\hat\rho_s-(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|_\infty^2\lesssim\frac{\beta_s^2}{M}\log\Big(\frac{\beta^2_{\max}}{\beta^2_{\min}}\cdot\frac{2k\cdot2^\ell}{\delta}\Big)\lesssim\frac{k(\ell+1)\log(k/p_\ell\delta)}{M}(\dots)$. In the second line we used $p_\ell\le1/2$ and $\frac{\beta^2_{\max}}{\beta^2_{\min}}\le\frac{8}{p_\ell^2+p_\ell/2^\ell}\le\frac{8\cdot2^\ell}{p_\ell^2}$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lemma37_log_simplification :
    ∀ (k p δ : ℝ) (ℓ : ℕ), 1 ≤ k → 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 → Real.log (8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ) ≤ 6 * ((ℓ : ℝ) + 1) * Real.log (k / (p * δ)) := by sorry

end QuantumOnePCA369.PauliPCA
