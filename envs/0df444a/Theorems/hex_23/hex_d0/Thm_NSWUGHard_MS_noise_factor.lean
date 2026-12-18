-- Prove2me | Theorems.hex_23.hex_d0.Thm_NSWUGHard_MS_noise_factor
-- name    : NSWUGHard.MS.noise_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:57:07.819734+00:00
-- url     : https://prove2.me/theorems/23d06683-6506-58e3-811d-7364f226c3fe
-- title:
--   Noise factorization of $\eta'_\varepsilon$
-- statement:
--   Let $0<\varepsilon<1$ and $\gamma=\varepsilon/54$. There is a probability distribution $\nu$ on $\{0,1,2\}^4$ whose two-dimensional marginals are uniform such that, for every $R$ and all $F_1,\dots,F_4:\{0,1,2\}^R\to\mathbb R$,
--   $$\mathbb E_{(x^1,\dots,x^4)\sim p_\varepsilon}\Big[\prod_{j=1}^4F_j(x^j)\Big]=\mathbb E_{(y^1,\dots,y^4)\sim\nu^{\otimes R}}\Big[\prod_{j=1}^4(T_{1-\gamma}F_j)(y^j)\Big],$$
--   where the columns $(y^1_i,\dots,y^4_i)$ are i.i.d. with law $\nu$. In words, $\eta'_\varepsilon$ is $\nu$ with independent noise applied to each coordinate.
--
--   This replaces the correlation-bound step of Mossel's theorem (Theorem 2.6) for the distribution $\eta'_\varepsilon$ of Section 3.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Section 3, Claim 3.2 and Definition 3.3, p. 10; Mossel (GAFA 2010) Theorem 6.6

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS
import Definitions.hex_2b.hex_56.Def_NSWUGHard_PEps

noncomputable section
open Classical

namespace NSWUGHard.MS

/-- Noise factorization of `η'_ε`: there is a balanced pairwise independent distribution `ν` on
`{0,1,2}^4` such that `η'_ε` is obtained from `ν` by applying the noise `T_{1-ε/54}` to each of the
four coordinates; consequently `E_{p_ε}[Π_j F_j(x^j)] = E_{ν^{⊗R}}[Π_j (T F_j)(y^j)]`. -/
theorem noise_factor (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ ν : (Fin 4 → Fin 3) → ℝ, (∀ w, 0 ≤ ν w) ∧ ∑ w, ν w = 1 ∧
      (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ s t : Fin 3,
        ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w j₁ = s ∧ w j₂ = t), ν w = 1 / 9) ∧
      ∀ (R : ℕ) (F : Fin 4 → Cube 2 R → ℝ),
        ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, F j (x j) =
          ∑ W : Fin R → Fin 4 → Fin 3,
            (∏ i : Fin R, ν (W i)) * ∏ j : Fin 4, noiseSmooth (ε / 54) (F j) (fun i => W i j) := by
  sorry

end NSWUGHard.MS
