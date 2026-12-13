-- Prove2me | Theorems.hex_0c.hex_fe.Thm_ElliottHalberstam_bilinear_largeSieve_characters
-- name    : ElliottHalberstam.bilinear_largeSieve_characters
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:37:10.906897+00:00
-- url     : https://prove2.me/theorems/0cfe44fe-d948-5683-8ea3-76e8cf01719c
-- title:
--   The bilinear large sieve for Dirichlet characters
-- statement:
--   For $Q \ge 1$, $K_0, N_0 \in \mathbb{Z}$, $K, N \in \mathbb{N}$ and complex sequences $a, b$,
--   $$\sum_{q=1}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi \bmod q}\Big|\sum_{m<K} a_m\,\chi(K_0+m)\Big|\,\Big|\sum_{n<N} b_n\,\chi(N_0+n)\Big| \le \sqrt{4K + 5Q^2 + 4}\,\sqrt{4N + 5Q^2 + 4}\;\|a\|_2\,\|b\|_2,$$
--   where $\sum^*$ runs over primitive characters and $\|a\|_2 = (\sum_{m<K}|a_m|^2)^{1/2}$, $\|b\|_2 = (\sum_{n<N}|b_n|^2)^{1/2}$.
--
--   _Role:_ the bilinear estimate behind the type II sums of Vaughan's identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/BilinearSieve.lean#L23-L61

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.bilinear_largeSieve_characters {Q : ℕ} (hQ : 1 ≤ Q) (K₀ N₀ : ℤ) (K N : ℕ)
    (a b : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ m ∈ range K, a m * χ ((K₀ + m : ℤ) : ZMod q)‖ *
            ‖∑ n ∈ range N, b n * χ ((N₀ + n : ℤ) : ZMod q)‖ ≤
      √(4 * K + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * N + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ m ∈ range K, ‖a m‖ ^ 2) * √(∑ n ∈ range N, ‖b n‖ ^ 2)) := by sorry
