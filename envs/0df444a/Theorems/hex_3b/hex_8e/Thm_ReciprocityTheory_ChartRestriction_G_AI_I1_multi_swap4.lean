-- Prove2me | Theorems.hex_3b.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_swap4
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.multi_swap4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:10:39.187919+00:00
-- url     : https://prove2.me/theorems/3b8e17cf-1ada-5c37-910a-789511e5c6eb
-- title:
--   I1: multi swap4
-- statement:
--   The I1 construction uses the multi swap4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L64-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L64-L88

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.multi_swap4 {V : Ideal (MRingOver F ι)} {n : ℕ} (hV : IsProjVarF V (n + 2))
    (J : Ideal (MRingOver F ι) → ℤ) {f g t₁ t₂ : MRingOver F ι} {α β γ δ : K → ℕ}
    (hf : IsMultiHomog f α) (hg : IsMultiHomog g β) (ht₁ : IsMultiHomog t₁ γ)
    (ht₂ : IsMultiHomog t₂ δ) (hfV : f ∉ V) (hgV : g ∉ V) (ht₁V : t₁ ∉ V) (ht₂V : t₂ ∉ V)
    (hft₁ : ∀ W ∈ divSupp V f, t₁ ∉ W) (hft₂ : ∀ W ∈ divSupp V f, t₂ ∉ W)
    (hgt₁ : ∀ W ∈ divSupp V g, t₁ ∉ W) (hgt₂ : ∀ W ∈ divSupp V g, t₂ ∉ W) :
    cycEval (fun W => cycEval J (ratDiv W t₁ t₂)) (ratDiv V f g) =
      cycEval (fun W => cycEval J (ratDiv W f g)) (ratDiv V t₁ t₂) := by sorry
