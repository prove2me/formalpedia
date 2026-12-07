-- Prove2me | Theorems.hex_47.hex_31.Thm_MixedTomoReduction_lemma_4_5
-- name    : MixedTomoReduction.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:22.159946+00:00
-- url     : https://prove2.me/theorems/473102cf-8065-5809-9882-a7e6a9745f51
-- title:
--   Operator-norm concentration of $\hat\rho_{\mathrm{avg}}$ (corrected: $0\le q\le2$ or $q>d$)
-- statement:
--   Let $d\ge1$, $P$ a $\tfrac12$-approximate unitary $(6d+1)$-design on $U(d)$, $|v\rangle$ a unit vector, and $\hat\rho_{\mathrm{avg}}=\frac1n\sum_{i=1}^n\hat\rho_i$ the average of $n$ independent single-copy estimates of Lemma 4.3 on $|v\rangle\langle v|^{\otimes n}$. For every $q$ with $0\le q\le2$, and for every $q>d$ (where the event is empty),
--   $$\Pr\big[\|\hat\rho_{\mathrm{avg}}-|v\rangle\langle v|\|_\infty\ge q\big]\le2\exp\Big((4\log3)\,d-\frac{nq^2}{704}\Big).$$
--
--   With $q=\sqrt\varepsilon$ this gives the $n=O((d+\log(1/\delta))/\varepsilon)$ sample bound of Theorem 1.2.
--
--   **Formalization Note** $\log$ is the natural logarithm ($e^{(4\log3)d}=3^{4d}$ bounds the size of the covering net).
--
--   Differences from the source:
--   - correction: no range for q (the lemma says "It holds that") → 0 ≤ q ≤ 2 or q > d; reason: the proof (p. 28) applies Eq. (20), valid "for all |z⟩ and 0 ≤ q ≤ 1", at q/2 after the covering-net bound (19), so it covers 0 ≤ q ≤ 2; for q > d the event is empty (‖ρ̂_avg − |v⟩⟨v|‖_∞ ≤ max(2, d) for d ≥ 2, and = 0 for d = 1); the printed claim is false for some q in (2, d]: n = 1, d = 4096, q = 4000 gives probability 1 (the eigenvalue d of ρ̂ makes ‖ρ̂ − |v⟩⟨v|‖_∞ ≥ d − 1) against the bound 2e^{−4727.6}, and for q < 0: d = n = 1, q = −100; the rest of (2, d] is neither proved nor refuted by the source; see DISPROOF.md
--   - generalization: P the approximate t-design of Theorem 4.2 on U(d), d a power of two → every probability measure P on U(d) that is a 1/2-approximate (6·d+1)-design, any dimension; reason: the statistical argument (Lemmas 4.3, 4.5) uses only the design property; the design of Theorem 4.2 is one such P
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 27, Lemma 4.5 (proof p. 28, Eq. (20))

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 4.5 (p. 27), for `0 ≤ q ≤ 2` (the range of the proof, which applies Eq. (20) at `q/2`)
and for `q > d` (where the event is empty):
`Pr[‖ρ̂_avg − |v⟩⟨v|‖_∞ ≥ q] ≤ 2 exp((4 log 3) d − n q²/704)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_4_5 (d : ℕ) (hd : 1 ≤ d) (P : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (hP : IsApproxDesign (1 / 2) (6 * d + 1) P) (v : Fin d → ℂ) (hv : IsUnitVec v)
    (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 2 ∨ (d : ℝ) < q) :
    gkktLaw P n (tensorPower n (pure v)) {ω | q ≤ opNorm (gkktAvg ω - pure v)} ≤
      ENNReal.ofReal (2 * Real.exp (4 * Real.log 3 * d - n * q ^ 2 / 704)) := by sorry

end MixedTomoReduction
