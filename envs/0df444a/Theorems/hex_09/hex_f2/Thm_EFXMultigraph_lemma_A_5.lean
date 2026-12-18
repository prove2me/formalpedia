-- Prove2me | Theorems.hex_09.hex_f2.Thm_EFXMultigraph_lemma_A_5
-- name    : EFXMultigraph.lemma_A_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:23.936586+00:00
-- url     : https://prove2.me/theorems/09f2f055-803d-519e-acdb-29c99fd64999
-- title:
--   Lemma A.5 — modified PR does not increase the maximum or the imbalance
-- statement:
--   Lemma A.5 (arXiv:2606.18665v1, p. 30). For a cancelable valuation $v$, if $PR(B_1,B_2,v)$ returns $(A_1,A_2)$, then $\max(v(A_1),v(A_2))\le\max(v(B_1),v(B_2))$ and $|v(A_1)-v(A_2)|\le|v(B_1)-v(B_2)|$.
--
--   Differences from the source:
--   - reading: the PR algorithm takes as input "a set of bundles" → the input bundles are pairwise disjoint (hypothesis); reason: the bundles of PR are parts of a partition of goods (Appendix A); every call in the paper (Algorithm 5) is on a partition of E_{i,j}
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Lemma A.5, p. 30 (PDF 30)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma A.5 (arXiv:2606.18665v1, pp. 30–31). For a cancelable valuation `v`, if the modified PR
algorithm `PR(B_1, B_2, v)` returns `(A_1, A_2)`, then `max(v(A_1), v(A_2)) ≤ max(v(B_1), v(B_2))`
and `|v(A_1) − v(A_2)| ≤ |v(B_1) − v(B_2)|`. -/
theorem lemma_A_5 {m : ℕ} (v : Finset (Fin m) → ℝ) (hnn : IsNonnegValuation v)
    (hmono : IsMonotoneValuation v) (hcanc : IsCancelable v) (B₁ B₂ A₁ A₂ : Finset (Fin m))
    (hdisj : Disjoint B₁ B₂) (hPR : ModPR v (B₁, B₂) (A₁, A₂)) :
    max (v A₁) (v A₂) ≤ max (v B₁) (v B₂) ∧ |v A₁ - v A₂| ≤ |v B₁ - v B₂| := by sorry

end EFXMultigraph
