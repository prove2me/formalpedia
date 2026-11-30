-- Prove2me | Theorems.hex_24.hex_71.Thm_OAI_EntropyRateDimension_FiniteRefinement_mean_deviation_le_coupling
-- name    : OAI.EntropyRateDimension.FiniteRefinement.mean_deviation_le_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T04:29:01.872799+00:00
-- url     : https://prove2.me/theorems/24716b96-52e5-4326-a624-1d3e59726436
-- title:
--   Mean deviation from cell means is bounded by a within-cell coupling
-- statement:
--   Let $p>0$ be weights on a finite set, $v$ a real function and $g$ a partition label, with cell masses $m(c)=\sum_{g(b)=c}p(b)$ and cell means $\bar v(c)=\sum_{g(b)=c}\frac{p(b)}{m(c)}v(b)$. Then
--   $$
--   \sum_ap(a)\,|v(a)-\bar v(g(a))|\le\sum_{a,b:\ g(a)=g(b)}\frac{p(a)p(b)}{m(g(a))}\,|v(a)-v(b)| .
--   $$
--
--   The right side is the transport cost of the coupling that pairs points of the same cell independently.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/FiniteRefinement.lean#L167-L201

import Mathlib
import Definitions.hex_8d.hex_be.Def_SelfSimilar
import Definitions.hex_ea.hex_a1.Def_OAI_MeasureTheory_SelfSimilar_Basic
import Definitions.hex_46.hex_f6.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy
import Definitions.hex_05.hex_3b.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution
import Definitions.hex_f0.hex_16.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy
import Definitions.hex_53.hex_8f.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid
import Definitions.hex_9c.hex_5a.Def_OAI_MeasureTheory_SelfSimilar_Boundary
import Definitions.hex_94.hex_34.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain
import Definitions.hex_3e.hex_ec.Def_OAI_MeasureTheory_SelfSimilar_FairPairs
import Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
import Definitions.hex_d3.hex_09.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling
import Definitions.hex_66.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement

open OAI OAI.EntropyRateDimension OAI.EntropyRateDimension.FiniteRefinement
universe uα uβ uγ
open scoped BigOperators ENNReal
open MeasureTheory
open FiniteEntropy
variable {α : Type uα} {β : Type uβ} [Fintype α] [DecidableEq β]

theorem OAI.EntropyRateDimension.FiniteRefinement.mean_deviation_le_coupling (p : α → ℝ) (v : α → ℝ) (g : α → β)
    (hp : ∀ a, 0 < p a) :
    (∑ a, p a * |v a-cellMean p v g (g a)|) ≤
      ∑ a, ∑ b, (if g a = g b then p a*p b/mass Finset.univ p g (g a) else 0) *
        |v a-v b| := by sorry
