-- Prove2me | Theorems.hex_17.hex_6d.Thm_ElliottHalberstam_bilinear_largeSieve_coupled
-- name    : ElliottHalberstam.bilinear_largeSieve_coupled
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:40:34.594307+00:00
-- url     : https://prove2.me/theorems/176d6a19-5d5e-53bc-9790-d79e9ffd5542
-- title:
--   The bilinear large sieve with coupled variables
-- statement:
--   Let $Q \ge 1$, $D \in \mathbb{N}$, $P \ge 1$, complex sequences $a, b$ and $K : \mathbb{N} \to \mathbb{N}$ with $K(d) < P$. Then
--   $$\sum_{q=1}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi}\Big|\sum_{d<D} a_d\chi(d)\sum_{k \le K(d)} b_k\chi(k)\Big| \le \mathrm{decoupleConst}(P)\,\sqrt{4D + 5Q^2 + 4}\,\sqrt{4P + 5Q^2 + 4}\,\|a\|_2\|b\|_2,$$
--   with $\|a\|_2$ over $d < D$, $\|b\|_2$ over $k < P$, and $\sum^*$ over primitive characters modulo $q$.
--
--   _Role:_ handles the hyperbolic summation region $dk \le N$ of the type II sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L293-L380

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.bilinear_largeSieve_coupled {Q : ℕ} (hQ : 1 ≤ Q) (D P : ℕ) [NeZero P] (a b : ℕ → ℂ)
    (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a d * χ (d : ZMod q) *
            ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖ ≤
      decoupleConst P * (√(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2))) := by sorry
