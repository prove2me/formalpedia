-- Prove2me | Theorems.hex_42.hex_69.Thm_QuantumOnePCA369_PauliPCA_variance_window_ratio
-- name    : QuantumOnePCA369.PauliPCA.variance_window_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:34.721129+00:00
-- url     : https://prove2.me/theorems/4269b8ab-520e-5963-afc8-6e30ce69d9de
-- title:
--   $\beta^2_{\max}/\beta^2_{\min}\le8\cdot2^\ell/p_\ell^2$ (proof of Lemma 3.7)
-- statement:
--   Let $k>0$, $p>0$ and $\ell\in\mathbb N$. With $\beta^2_{\max}=24k$ and $\beta^2_{\min}=3k(p^2+p/2^\ell)$ as in Algorithm 3,
--
--   $$\frac{\beta^2_{\max}}{\beta^2_{\min}}=\frac{24k}{3k\,(p^2+p/2^\ell)}\ \le\ \frac{8\cdot2^\ell}{p^2} .$$
--
--   In the proof of Lemma 3.7 this bounds the logarithmic factor $\log(\beta^2_{\max}/\beta^2_{\min})$ of Lepskii's method by $O(\ell+\log(1/p_\ell))$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.7 (p. 12): "In the second line we used $p_\ell\le1/2$ and $\frac{\beta^2_{\max}}{\beta^2_{\min}}\le\frac{8}{p_\ell^2+p_\ell/2^\ell}\le\frac{8\cdot2^\ell}{p_\ell^2}$. The claim follows by summing." Algorithm 3, line 1: $\beta^2_{\min}=3k(p_\ell^2+p_\ell/2^\ell)$, $\beta^2_{\max}=24k$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem variance_window_ratio :
    ∀ (k p : ℝ) (ℓ : ℕ), 0 < k → 0 < p → 24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) ≤ 8 * 2 ^ ℓ / p ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
