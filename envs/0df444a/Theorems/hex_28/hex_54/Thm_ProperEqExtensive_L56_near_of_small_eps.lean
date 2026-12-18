-- Prove2me | Theorems.hex_28.hex_54.Thm_ProperEqExtensive_L56_near_of_small_eps
-- name    : ProperEqExtensive.L56.near_of_small_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:23:06.664561+00:00
-- url     : https://prove2.me/theorems/28549efa-2f26-59c8-8584-f4d19ad0765b
-- title:
--   Small-$\varepsilon$ sequentially proper equilibria are near proper equilibria (qualitative Lemma 5.6)
-- statement:
--   Let $\Gamma$ be an extensive-form game and $\delta>0$. Then there is $\varepsilon_0>0$ with the following property. For every $\varepsilon\in(0,\varepsilon_0]$, every $\varepsilon$-sequentially proper equilibrium $x$ of $\Gamma$ (in the floored LP (4) sense) lies within Euclidean distance $\delta$ of some normal-form proper equilibrium $x^*$:
--
--   $$\|x - x^*\|_2 \le \delta .$$
--
--   This is the qualitative content of Lemma 5.6 for the circuit of Lemma 5.4: sufficiently strongly perturbed equilibria are close to exact proper equilibria. The paper's Lemma 5.6 additionally gives an explicit bound $\varepsilon_0\ge\delta^{2^{O(d^3|G|)}}$ via the existential theory of the reals. That explicit bound is what membership in $\mathrm{FIXP}_a$ requires; the present statement only asserts existence.
--
--   **Formalization Note** The floored convention requires every sequence probability of player $i$ to be at least $(\varepsilon/2)^{m_i}$; distance is `EFG.profDist`, the Euclidean distance over all players' coordinates.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (qualitative form), p. 15, combined with Theorem 4.2 (p. 10) and LP (4) (p. 9).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem near_of_small_eps (Γ : EFG) (δ : ℝ) (hδ : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x → ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ := by sorry

end ProperEqExtensive.L56
