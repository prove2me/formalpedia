-- Prove2me | Theorems.hex_0e.hex_ca.Thm_SymQStab_Nine_slab03SmallW1Upper
-- name    : SymQStab.Nine.slab03SmallW1Upper
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T13:38:30.64548+00:00
-- url     : https://prove2.me/theorems/0ecaf8c6-5ad7-587a-a259-81b1b6f8a087
-- title:
--   Slab 03 $[2/5, 93/200]$ with $9/40 < W_1(g) \le 1/2$
-- statement:
--   ## Slab 03, level-one weight in $(9/40, 1/2]$
--
--   Let $N \ge 0$ and let $g : \{-1,1\}^N \to \{-1,1\}$ be a balanced, monotone Boolean function that is not a dictator or anti-dictator $\pm x_i$. Write $T_\rho$ for the Bonami--Beckner noise operator, $\hat g(\{i\}) = \mathbb{E}[g(x)\,x_i]$ for the level-one Fourier coefficients, $W_1(g) = \sum_i \hat g(\{i\})^2$ for the level-one Fourier weight, and $F_9(t) = 36t^2 + 126t^4 + 84t^6 + 9t^8 = 256\,S_9(t) - 1$ for the shifted symmetric $q = 9$ potential.
--
--   If $9/40 < W_1(g) \le 1/2$, then for every $\rho \in [2/5, 93/200]$,
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[F_9(T_\rho g(x))\bigr] < F_9(\rho).
--   $$
--
--   This is the part of `SymQStab.Nine.slab03SmallW1` (slab $03 = [2/5, 93/200]$ of the Section 4.11 interior cover, restricted to $W_1(g) \le 1/2$) that is not covered by the Parseval moment estimate combining $\mathbb{E}[(T_\rho g)^2] = \sum_S \rho^{2|S|}\hat g(S)^2$ with $\mathbb{E}|T_\rho g| \ge \mathbb{E}[g\,T_\rho g] = \sum_S \rho^{|S|}\hat g(S)^2$; that estimate covers $W_1(g) \le 9/40$ on the whole slab. Together with it, this statement reduces `SymQStab.Nine.slab03SmallW1`.
-- source:
--   A. Javanmard, V. Mirrokni, D. P. Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Section 4.11 (interior slab 03 = [2/5, 93/200]), level-one weight band 9/40 < W_1 <= 1/2

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab03SmallW1Upper :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      9 / 40 < W1 g → W1 g ≤ 1 / 2 → 2 / 5 ≤ ρ → ρ ≤ 93 / 200 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
