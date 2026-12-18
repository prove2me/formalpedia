-- Prove2me | Theorems.hex_0e.hex_5e.Thm_ExplainInfoDesign_theorem_4_2
-- name    : ExplainInfoDesign.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:05.847573+00:00
-- url     : https://prove2.me/theorems/0e5e353a-7660-5372-b240-8437fdfbdc17
-- title:
--   Theorem 4.2 — uniform prior on [0,1]^m: PoE^rect(I, K) ≥ ⌊K/(1+4^m)⌋/(K 2^m (3^m−1)(m+1)^{m+1})
-- statement:
--   **Theorem 4.2.** For any instance $\mathcal I=(F,u)$ with uniform prior $F$ over $[0,1]^m$, for any positive integer $K$,
--   $$\mathrm{PoE}^{\mathrm{rect}}(\mathcal I,K)\ge\frac{\lfloor K/(1+4^m)\rfloor}{K2^m(3^m-1)(m+1)^{m+1}}.$$
--   Formally, $m\ge1$, $u$ upper semicontinuous with values in $[0,1]$, and $\mathrm{OPT}^{\mathrm{rect}}_{\mathcal I}(K)\ge c\cdot\mathrm{OPT}_{\mathcal I}(K)$ with that constant $c$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: PoE as the ratio OPT^·_I(K)/OPT_I(K) and its infimum over the class → a multiplicative bound for every instance of the class plus matching instances with OPT_I(K) > 0; reason: OPT_I(K) can be 0 (u = 0 at every attainable posterior mean); no division by zero
--   - encoding: OPT as a max → real supremum (iSup) over the policies of the class; reason: the values lie in [0, 1], the class is nonempty; attainment is Lemma 4.1 / Corollary 4.1
--   - encoding: ⌊K/(1+4^m)⌋ → natural-number division K / (1 + 4^m); reason: the floor of the quotient
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Theorem 4.2, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Theorem 4.2** (arXiv:2508.14196v4, p. 22). For any instance `I = (F, u)` with uniform prior
`F` over `[0, 1]^m` and any positive integer `K`,
`PoE^rect(I, K) ≥ ⌊K/(1 + 4^m)⌋ / (K 2^m (3^m - 1)(m + 1)^{m+1})`.

**Formalization Note.** Stated multiplicatively: `OPT^rect_I(K) ≥ c · OPT_I(K)`. `⌊K/(1+4^m)⌋`
is natural-number division. -/
theorem theorem_4_2 (m : ℕ) (hm : 1 ≤ m) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (hK : 1 ≤ K) :
    ((K / (1 + 4 ^ m) : ℕ) : ℝ) /
        ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ (m + 1)) * OPT (unifCube m) u K ≤
      OPTrect (unifCube m) u K := by sorry

end ExplainInfoDesign
