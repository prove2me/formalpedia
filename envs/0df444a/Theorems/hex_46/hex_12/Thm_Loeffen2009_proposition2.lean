-- Prove2me | Theorems.hex_46.hex_12.Thm_Loeffen2009_proposition2
-- name    : Loeffen2009.proposition2
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:55:20.906833+00:00
-- url     : https://prove2.me/theorems/46123327-1e99-516f-9ba7-4cecba3447ba
-- title:
--   Proposition 2: value of the two-threshold strategy
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. For any $0\le a<b$ and $x\ge0$, the strategy which pays a lump sum reducing the reserve to $a$ on reaching $b$ (or immediately if the initial reserve is at least $b$) is admissible. Its expected discounted net dividends, counted at or before ruin, equal $$v_{a,b}(x)=\begin{cases}\dfrac{b-a-\beta}{W(b)-W(a)}W(x),&0\le x\le b,\\ x-a-\beta+\dfrac{b-a-\beta}{W(b)-W(a)}W(a),&x>b.\end{cases}$$ The value is signed, including when a dividend is smaller than its transaction cost.
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 7–8. The initial intervention and ruin endpoint are explicit; see mission description.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.proposition2
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β) :
    ∀ a b x : ℝ, 0 ≤ a → a < b → 0 ≤ x →
      Loeffen2009.admissible X x (Loeffen2009.strategy X x a b) ∧
      Loeffen2009.dividendValue X q x β (Loeffen2009.strategy X x a b) =
        (Loeffen2009.analyticValue W β a b x : EReal) := by sorry
