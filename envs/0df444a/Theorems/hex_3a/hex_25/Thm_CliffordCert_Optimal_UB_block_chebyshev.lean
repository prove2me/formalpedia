-- Prove2me | Theorems.hex_3a.hex_25.Thm_CliffordCert_Optimal_UB_block_chebyshev
-- name    : CliffordCert.Optimal.UB.block_chebyshev
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:39.749635+00:00
-- url     : https://prove2.me/theorems/3a257e9a-9072-5909-a8fc-9968ead107d0
-- title:
--   Chebyshev's inequality for the average of independent finite random variables
-- statement:
--   Let $L\ge1$ and let $Z_1,\dots,Z_L$ be independent random variables, where $Z_i$ takes the value $x_i(\omega)$ with probability $p_i(\omega)$ on a finite set $\Omega$ ($p_i\ge0$, $\sum_\omega p_i(\omega)=1$). Write $\mu_i=\sum_\omega p_i(\omega)x_i(\omega)$ and $v_i=\sum_\omega p_i(\omega)(x_i(\omega)-\mu_i)^2$. Then for every $a>0$,
--   $$\Pr\Big[\Big|\frac1L\sum_iZ_i-\frac1L\sum_i\mu_i\Big|\ge a\Big]\le\frac{\sum_iv_i}{L^2a^2},$$
--   where the probability is computed in the product distribution $\prod_ip_i(\omega_i)$ on $\Omega^L$.
--
--   This is the form of Chebyshev's inequality used for the block estimator $\widehat D=\frac1L\sum_iZ_i$ in the proof of Theorem 3.
-- source:
--   Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, Lemma 1 (Chebyshev) applied as in the proof of Theorem 3, Eq. (28)

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem UB.block_chebyshev {Ω : Type} [Fintype Ω] {L : ℕ} (hL : 0 < L)
    (p x : Fin L → Ω → ℝ) (hp : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (a : ℝ) (ha : 0 < a) :
    ∑ z : Fin L → Ω, (if a ≤ |(∑ i, x i (z i)) / L - (∑ i, ∑ ω, p i ω * x i ω) / L| then
        ∏ i, p i (z i) else 0) ≤
      (∑ i, ∑ ω, p i ω * (x i ω - ∑ ω', p i ω' * x i ω') ^ 2) / ((L : ℝ) ^ 2 * a ^ 2) := by sorry
end CliffordCert.Optimal
