-- Prove2me | Theorems.hex_22.hex_dd.Thm_Helfgott_etaTwo_second_case_typeI_book
-- name    : Helfgott.etaTwo_second_case_typeI_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T04:50:40.261138+00:00
-- url     : https://prove2.me/theorems/22ddb5bc-107d-55f2-8e81-b4f0ed4a4d1c
-- title:
--   [H,§6.3.2] second choice, Type I block: $|S_{I,\log}|+|S_{I'}|\le(0.0717L^2+3199.9L+8471)T^2$
-- statement:
--   ## [H, §4.2] second-choice Type I: cases (a),(b) of §6.3.2, Type I block
--
--   Let $z\ge2.16\cdot10^{20}$, $T=z^{1/3}$, and $2\alpha\equiv a/q+\delta/z$ with $(a,q)=1$, the *second-choice* quality $Q_0=T^2/349$ (i.e. $q\le T^2/349$ and $|\delta|/z\le1/(q\,T^2/349)$). Then with $U=\lfloor1225T\rfloor$, $V=\lfloor T/3\rfloor$,
--   $$\|S_{I,\log}(\alpha;z,U)\|+\|S_{I'}(\alpha;z,U,V)\|\ \le\ \big(0.0717L^2+3199.9L+8471.0\big)T^2,\qquad L=\log T .$$
--
--   **Proof content.** `typeI_second` (`MinorArcs/SecondTypeI1.lean` + `SecondTypeI2.lean`), i.e. [H, §4.2] Lemmas 4.2.2–4.2.4 applied at the second-choice parameters:
--   * $S_{I,\log}$: Lemma 4.2.4 with $D=U$, giving $0.0717L^2T^2+O(LT^2+\log x)$ — the `typeILog` part of `TypeILogProof.lean` ($\asymp1255$ lines), via the $\mu$-sum estimate `muSum` and TrigSums 4.1.1–4.1.3;
--   * $S_{I'}$: Lemma 4.2.3 with $U,V$, giving the $3199.9L\,T^2+8471T^2$ part (`TypeI2Proof.lean` + `TypeI2Rest.lean`);
--   * the $V\le x/4$, $(m,r)=1$ bookkeeping, $|\eta_2|_1=1$, $|\widehat{\eta_2''}|_\infty\le c_0=31.521$ are facts already contained in the definition module / `InnerSums`.
--
--   No Type II content enters here; case (c) (the bridge) is handled elsewhere, so this node does not need the `|\delta|>8$ clause beyond the parent's `hcase` disjunction.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondTypeI1.lean`, `SecondTypeI2.lean`, `TypeILogProof.lean`, `TypeI2Proof.lean`, `TypeI2Rest.lean`; [H, §4.2].
-- source:
--   calr3/ternary-goldbach SecondTypeI1.lean + SecondTypeI2.lean (typeI_second)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeI_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeILog α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)‖ +
        ‖typeI2 α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)
          (Nat.floor (z ^ (1 / 3 : ℝ) / 3) : ℝ)‖ ≤
      (0.0717 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3199.9 * Real.log (z ^ (1 / 3 : ℝ)) + 8471.0) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by sorry

end Helfgott
