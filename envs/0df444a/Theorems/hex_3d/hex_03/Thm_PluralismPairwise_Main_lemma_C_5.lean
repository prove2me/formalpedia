-- Prove2me | Theorems.hex_3d.hex_03.Thm_PluralismPairwise_Main_lemma_C_5
-- name    : PluralismPairwise.Main.lemma_C_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:18.254911+00:00
-- url     : https://prove2.me/theorems/3d0307c7-9094-5927-a5d4-b1200734acb9
-- title:
--   Lemma C.5 — query latent states equal rule-level relations
-- statement:
--   In every perfectly separable model with a unanimous rule aggregator, the forward and reverse query scores equal the corresponding rule-level directional scores between any two projections. Therefore, for every threshold pair and each of the four states, the query's latent state equals that state if and only if the projected rules have the corresponding rule-level latent relation.
--
--   Differences from the source:
--   - encoding: the source allows either decisive relation in the overlapping zero case → Lean uses the same fixed forward tie-break in both classifications; reason: independent arbitrary assignments would make the equivalence false
-- source:
--   arXiv:2607.02672v2, Lemma C.5, pp. 74--75 (PDF 75--76)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma C.5, pp. 74--75 (PDF 75--76), using the
same fixed decisive-state tie-break on both sides. -/
theorem lemma_C_5 {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (hunanimous : Unanimous phi) (M : PriorityModel I (Rule X Y))
    (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (hsep : PerfectlySeparableModel M) (tauR tauK : ℝ)
    (htauR : tauR ∈ Set.Icc (0 : ℝ) 2) (htauK : tauK ∈ Set.Icc (0 : ℝ) 1)
    (q : Query X Y)
    (F : Rule X Y) :
    directionalPlus phi M q = ruleDirectionalPlus M (project F q.x q.y) (project F q.x q.y') ∧
    directionalMinus phi M q = ruleDirectionalMinus M (project F q.x q.y) (project F q.x q.y') ∧
    ∀ state : Response,
      latentState phi M tauR tauK q = state ↔
        ruleLatentRelation M tauR tauK (project F q.x q.y) (project F q.x q.y') = state := by sorry

end PluralismPairwise.Main
