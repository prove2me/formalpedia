-- Prove2me | Theorems.hex_07.hex_df.Thm_PhotonicLXEB_proposition_14
-- name    : PhotonicLXEB.proposition_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:16.988999+00:00
-- url     : https://prove2.me/theorems/07df9064-278f-53df-a98b-efefdb0f6242
-- title:
--   Proposition 14: Hunter-Jones conjecture for $t=2$, $\mathbb E|\mathrm{per}\,U|^4/(\mathbb E|\mathrm{per}\,U|^2)^2\to2$
-- statement:
--   For $U\sim\mathrm{Haar}(n)$ and $X_U=|\mathrm{per}(U)|^2$,
--   $$\lim_{n\to\infty}\frac{\mathbb E_{U\sim\mathrm{Haar}(n)}[X_U^2]}{\big(\mathbb E_{U\sim\mathrm{Haar}(n)}[X_U]\big)^2}=2.$$
--   The paper proves the upper half and takes the lower half from [47, Thm 5.2]; the statement is the full limit.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15258v2, Proposition 14, p. 49

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open MeasureTheory Filter Topology

namespace PhotonicLXEB

/-- **Proposition 14** (Hunter-Jones conjecture for `t = 2`), Kolarovszki, Kaposi, Zimborás,
Oszmaniec, arXiv:2604.15258v2, Proposition 14, Eqs. (E9)–(E10), p. 49. For `U ∼ Haar(n)` and
`X_U = |per(U)|²`, `lim_{n→∞} E[X_U²] / (E[X_U])² = 2`. -/
theorem proposition_14 :
    Tendsto (fun n : ℕ =>
        (∫ U, ‖(U : Matrix (Fin n) (Fin n) ℂ).permanent‖ ^ 4
            ∂QAdvFew.PoQOracle.Supplement.haarU (Fin n)) /
          (∫ U, ‖(U : Matrix (Fin n) (Fin n) ℂ).permanent‖ ^ 2
            ∂QAdvFew.PoQOracle.Supplement.haarU (Fin n)) ^ 2)
      atTop (𝓝 2) := by sorry

end PhotonicLXEB
