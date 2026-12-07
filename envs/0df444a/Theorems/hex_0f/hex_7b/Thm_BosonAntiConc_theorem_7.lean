-- Prove2me | Theorems.hex_0f.hex_7b.Thm_BosonAntiConc_theorem_7
-- name    : BosonAntiConc.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:33.809775+00:00
-- url     : https://prove2.me/theorems/0f7b00bd-d5d9-5a8f-9d7e-a9513ff8b8b1
-- title:
--   Theorem 7 — scaling of $P_2(m,n)$ for $m=cn^\beta$ (corrected: error term of (iii) for $6/5<\beta<2$)
-- statement:
--   Fix constants $c>0$ and $\beta\ge1$, and let $m=m(n)$ be a number of modes with $m(n)\ge n$ and $|m(n)-cn^\beta|\le1$ for all large $n$ (the paper's $m=cn^\beta\ge n$, rounded to an integer). Then, as $n\to\infty$:
--
--   1. **Dilute regime** ($\beta>2$): $P_2(m,n)\sim n$, i.e. $P_2(m,n)/n\to1$.
--   2. **Quadratic regime** ($\beta=2$): $P_2(m,n)\sim\sqrt{2c}\,D_+\!\big(1/\sqrt{2c}\big)\,n$, where $D_+(y)=\frac12\int_0^\infty e^{-t^2/4}\sin(yt)\,dt$ is the Dawson function.
--   3. **Non-dilute regime** ($\beta<2$): for every $0<\beta'<\beta$,
--   $$P_2(m,n)=\frac mn+1+O\big(n^{-\beta'/2}+n^{2\beta-3}\big).$$
--   4. In particular, for $1\le\beta\le6/5$ the second error term is absorbed: $P_2(m,n)=\frac mn+1+O(n^{-\beta'/2})$ for every $0<\beta'<\beta$, as printed in (E106).
--   5. **Linear regime** ($\beta=1$, $m=cn$): for every $0<\delta<1$, $P_2(m,n)=c+1+O(n^{-\delta/2})$.
--
--   The printed (E106) claims the error $O(n^{-\beta'/2})$ for all $\beta<2$; this fails for $6/5<\beta<2$, where $P_2-m/n-1$ is of exact order $c^2n^{2\beta-3}$ (for $\beta=3/2$, $c=1$ it tends to $1$). The proof's step (E125) drops the $O(y^{-3})$ term of the Dawson expansion (E123), which contributes $\approx m^2/n^3$.
--
--   **Formalization Note** Statements (1)–(2) are ratio limits: the additive reading $P_2=n+o(1)$ of (E103) is false for $2<\beta\le3$. Big-O is `Asymptotics.IsBigO` along `atTop`.
--
--   Differences from the source:
--   - correction: (iii) P_2(m,n) = m/n + 1 + O(n^{−β′/2}) for all β < 2 and 0 < β′ < β → P_2(m,n) = m/n + 1 + O(n^{−β′/2} + n^{2β−3}) for β < 2; the printed form for β ≤ 6/5; reason: the printed claim is false for 6/5 < β < 2: the O(y^{−3}) term of the Dawson expansion (E123), dropped in (E125), contributes ≈ c² n^{2β−3}; with c = 1, β = 3/2, P_2 − m/n − 1 → 1 (1.04 at n = 10⁴); see DISPROOF.md
--   - reading: (E103) P_2 ∼ n + o(1); (E104) P_2 ∼ √(2c) D_+(1/√(2c)) n + o(1) → P_2/n → 1 and P_2/n → √(2c) D_+(1/√(2c)); reason: ∼ is asymptotic equivalence; the additive reading P_2 = n + o(1) is false for 2 < β ≤ 3 (P_2 − n ≈ −n³/(3m))
--   - correction: m = c n^β (an integer only for special c, β), m ≥ n → any m(n) ∈ ℕ with |m(n) − c n^β| ≤ 1 and m(n) ≥ n for all large n; reason: integrality: m must be a natural number; the conclusions are insensitive to O(1) changes of m, and the exact case is included when c n^β is an integer
--   - reading: (E107) in the linear regime m = cn → the case β = 1 of the same hypotheses; reason: m = cn is β = 1
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section E 3, Theorem 7, p. 53 (Eqs. (E103)–(E107)); proof pp. 53–55 (Eqs. (E120)–(E127))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Theorem 7** (scaling of the normalized average outcome-collision probability;
arXiv:2604.14323v1, Theorem 7, p. 53), **corrected in part (iii)**. Fix `c > 0`, `β ≥ 1`, and a
sequence of mode numbers `m(n) ∈ ℕ` with `|m(n) − c n^β| ≤ 1` and `m(n) ≥ n` for all large `n`
(the paper's `m = c n^β ≥ n`, rounded to an integer). Then, as `n → ∞`:
1. (dilute, `β > 2`) `P₂(m,n) ∼ n`, i.e. `P₂(m,n)/n → 1`;
2. (quadratic, `β = 2`) `P₂(m,n) ∼ √(2c) D₊(1/√(2c)) n`, with `D₊` the Dawson function;
3. (non-dilute, `β < 2`) for every `0 < β' < β`,
   `P₂(m,n) = m/n + 1 + O(n^{−β'/2} + n^{2β−3})` (corrected error term); in particular
4. for `β ≤ 6/5`, `P₂(m,n) = m/n + 1 + O(n^{−β'/2})` for every `0 < β' < β` (the printed (E106));
5. (linear, `β = 1`, `m = cn`) for every `0 < δ < 1`, `P₂(m,n) = c + 1 + O(n^{−δ/2})`. -/
theorem theorem_7 (c β : ℝ) (hc : 0 < c) (hβ : 1 ≤ β) (m : ℕ → ℕ)
    (hmn : ∀ᶠ n in atTop, |(m n : ℝ) - c * (n : ℝ) ^ β| ≤ 1 ∧ n ≤ m n) :
    (2 < β → Tendsto (fun n : ℕ => P2 (m n) n / n) atTop (𝓝 1)) ∧
    (β = 2 → Tendsto (fun n : ℕ => P2 (m n) n / n) atTop
      (𝓝 (Real.sqrt (2 * c) * dawson (1 / Real.sqrt (2 * c))))) ∧
    (β < 2 → ∀ β' : ℝ, 0 < β' → β' < β →
      (fun n : ℕ => P2 (m n) n - (m n : ℝ) / n - 1) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-β' / 2) + (n : ℝ) ^ (2 * β - 3))) ∧
    (β ≤ 6 / 5 → ∀ β' : ℝ, 0 < β' → β' < β →
      (fun n : ℕ => P2 (m n) n - (m n : ℝ) / n - 1) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-β' / 2))) ∧
    (β = 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      (fun n : ℕ => P2 (m n) n - c - 1) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-δ / 2))) := by sorry

end BosonAntiConc
