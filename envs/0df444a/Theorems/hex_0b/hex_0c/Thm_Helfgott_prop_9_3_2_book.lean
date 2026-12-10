-- Prove2me | Theorems.hex_0b.hex_0c.Thm_Helfgott_prop_9_3_2_book
-- name    : Helfgott.prop_9_3_2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T05:43:07.945696+00:00
-- url     : https://prove2.me/theorems/0b0c24b0-3a09-53ee-a08b-b3b853db29e5
-- statement:
--   [H, Prop 9.3.2]（已证，含显式常数）：令 $\eta(t)=t^2e^{-t^2/2}$，$x\ge1$，$\chi$ 为模 $q$ 的原特征，假设 GRH 在高度 $T_0\ge\max(10\pi|\delta|,50)$ 内成立，则 $$\sum_n \Lambda(n)\chi(n)e(\delta n/x)\eta(n/x)=[q=1]\,\hat\eta(-\delta)\,x+O^*(\mathrm{err932N}(q,T_0,\delta,x))\,x,$$ 其中 $q=1$ 时用 $\mathrm{errZ}$，$q\ge2$ 时用 $\mathrm{errNew}$。

import Mathlib
import Definitions.hex_9c.hex_88.Def_Helfgott_GRH
import Definitions.hex_1b.hex_ce.Def_Helfgott_ExplicitBound
import Definitions.hex_76.hex_5c.Def_Helfgott_ZetaBound
import Definitions.hex_27.hex_41.Def_Helfgott_Prop932C
open Real MeasureTheory FourierTransform
open scoped BigOperators ArithmeticFunction.vonMangoldt
open TernaryGoldbach
open TernaryGoldbach.MajorArcs
open TernaryGoldbach.Helfgott

namespace Helfgott

theorem prop_9_3_2_book {x : ℝ} (hx : 1 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * phi (n / x) : ℝ) : ℂ)) (δ / x) -
        (if q = 1 then 𝓕 (fun u => (phiPos u : ℂ)) (-δ) * x else 0)‖ ≤ err932N q T0 δ x * x := by
  sorry

end Helfgott
