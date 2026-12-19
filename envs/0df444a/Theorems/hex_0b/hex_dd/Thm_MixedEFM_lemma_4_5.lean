-- Prove2me | Theorems.hex_0b.hex_dd.Thm_MixedEFM_lemma_4_5
-- name    : MixedEFM.lemma_4_5
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-18T17:01:27.301354+00:00
-- url     : https://prove2.me/theorems/0bddd892-66ee-5bec-8b05-ca154b4cbf1c
-- title:
--   Lemma 4.5 (corrected: chore-maximality relative to remaining $Z$)
-- statement:
--   For every execution of Algorithm 2, if chores remain, every output meta-good becomes strictly negative for every agent after adding any chore still in $Z$; output interest sets are pairwise disjoint. A fixed resolution is polynomial-time computable on rational binary inputs.
--
--   Differences from the source:
--   - correction: chore-maximality against every objective chore outside the meta-good → chore-maximality against the chores remaining in $Z$; reason: line 10 and the p.15 use support only this form; with values $(10,-100,-1,-20)$ and $(-100,10,-1,-20)$, absorbing $c_1$ into the second meta-good leaves $c_2$ but the first meta-good remains non-negative with $c_1$.
--   - encoding: Algorithm 2 runs in polynomial time → one total `CookPvsNP.PolyTimeComputable` function on canonical binary codes returns an output satisfying the free-choice execution relation; reason: explicit machine model and encoding.
-- source:
--   arXiv:2511.04891v2, Lemma 4.5, p. 15; corrected by Algorithm 2 line 10 and termination text, p. 14

import Definitions.hex_26.hex_f8.Def_MixedEFM_Algorithm2Output

namespace MixedEFM

/-- Lemma 4.5, corrected in clause (i) to the chores still in `Z`, exactly the termination
condition of Algorithm 2 (arXiv:2511.04891v2, pp.14--15). -/
theorem lemma_4_5 :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item) (out : BundleState Item),
      Algorithm2Output I out →
        (out.chores.Nonempty →
          ∀ S ∈ out.blocks, Bundles.ChoreMaximalWithin I S out.chores) ∧
        (∀ S ∈ out.blocks, ∀ T ∈ out.blocks, S ≠ T →
          Disjoint (Bundles.InterestSet I S) (Bundles.InterestSet I T))) ∧
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ I : RatInstance, ∃ out : BundleState (Fin I.m),
        f I.code = bundleStateCode out ∧ Algorithm2Output I.toModel out := by sorry

end MixedEFM
