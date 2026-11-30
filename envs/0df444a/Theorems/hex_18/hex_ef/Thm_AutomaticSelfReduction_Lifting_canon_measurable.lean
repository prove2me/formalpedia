-- Prove2me | Theorems.hex_18.hex_ef.Thm_AutomaticSelfReduction_Lifting_canon_measurable
-- name    : AutomaticSelfReduction.Lifting.canon_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:02:57.044065+00:00
-- url     : https://prove2.me/theorems/18ef11b4-6988-5c0d-916a-56faafa20041
-- title:
--   Measurability of canonical states and labels
-- statement:
--   In the canonical tree model (definition `AutomaticSelfReduction_Lifting_Canon`), the map sending a root record and its subtrees to the state of the root after $t$ rounds is measurable, and for every $(t+1)$-round white algorithm $A$, every port $j$ of the root and every label $\ell$, the set of pairs (shared sample, tree) for which $A$ outputs $\ell$ at the child on port $j$ is measurable.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, §4 (printed p. 12): algorithms are measurable maps on views

import Definitions.hex_f7.hex_2c.Def_AutomaticSelfReduction_Lifting_Canon

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem canon_measurable {S : Type} [MeasurableSpace S] {L : Type} {Δ δ t : ℕ}
    (A : Algorithm S L Δ δ (t + 1)) :
    Measurable (fun R : Tape × (Fin δ → CTree Δ δ (t + 2)) => rstate t R.1 R.2) ∧
    ∀ (j : Fin δ) (ℓ : L),
      MeasurableSet {z : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) | clabel A z.1 z.2.1 z.2.2 j = ℓ} := by sorry

end AutomaticSelfReduction.Lifting
