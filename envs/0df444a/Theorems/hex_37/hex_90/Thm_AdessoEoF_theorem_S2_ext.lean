-- Prove2me | Theorems.hex_37.hex_90.Thm_AdessoEoF_theorem_S2_ext
-- name    : AdessoEoF.theorem_S2_ext
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:34.491633+00:00
-- url     : https://prove2.me/theorems/37904927-d13c-535f-88f5-e3a1ab3fb962
-- title:
--   Extension of Theorem S2 to finite-energy Schmidt spectra (Eqs. (S54)–(S57))
-- statement:
--   Let $c_0\ge c_1\ge\cdots\ge0$ with $\sum_nc_n^2=1$ and finite first moment $\sum_nn\,c_n^2<\infty$ (a finite-energy Schmidt spectrum), and let $0<t<1$. Then there is a sequence $\tilde c_n\ge0$ with $\sum_n\tilde c_n^2=1$ such that, for all $n$,
--
--   $$
--   \tilde c_{n+1}\le t\tilde c_n,\qquad H(\tilde c^2)\le H(c^2),\qquad \sum_n(n+1)(t\tilde c_n-\tilde c_{n+1})^2\le\sum_n(n+1)\big((tc_n-c_{n+1})_+\big)^2 .
--   $$
--
--   It passes the compression of Theorem S2 to infinite spectra, as needed for finite-energy states.
--
--   Differences from the source:
--   - reading: an arbitrary finite-energy Schmidt spectrum → a decreasing nonnegative normalized sequence with $\sum_n n c_n^2<\infty$; reason: this is the finite-energy property (S7) used in the passage to the limit
--   - encoding: entropy and the two series → sums of nonnegative terms in $[0,\infty]$; reason: same values; a divergent sum is $\infty$
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 10, Eqs. (S54)-(S57)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars

open scoped ENNReal

namespace AdessoEoF

/-- **Extension of Theorem S2 to finite-energy spectra.** arXiv:2608.01909v3, p. 10,
Eqs. (S54)–(S57). Let `c₀ ≥ c₁ ≥ ⋯ ≥ 0` with `∑ₙ cₙ² = 1` and finite first moment
`∑ₙ n cₙ² < ∞`, and let `0 < t < 1`. Then there is a nonnegative `c̃` with `∑ₙ c̃ₙ² = 1`,
`c̃_{n+1} ≤ t c̃ₙ` for all `n`, `H(c̃²) ≤ H(c²)` and
`∑ₙ (n+1)(t c̃ₙ − c̃_{n+1})² ≤ ∑ₙ (n+1)((t cₙ − c_{n+1})_+)²`. -/
theorem theorem_S2_ext (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hmono : Antitone c)
    (hnorm : HasSum (fun n => c n ^ 2) 1) (hmom : Summable (fun n : ℕ => (n : ℝ) * c n ^ 2))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ct : ℕ → ℝ, (∀ n, 0 ≤ ct n) ∧ HasSum (fun n => ct n ^ 2) 1 ∧
      (∀ n, ct (n + 1) ≤ t * ct n) ∧
      seqEntropy (fun n => ct n ^ 2) ≤ seqEntropy (fun n => c n ^ 2) ∧
      dirichletF t ct ≤ defectSum t c := by sorry

end AdessoEoF
