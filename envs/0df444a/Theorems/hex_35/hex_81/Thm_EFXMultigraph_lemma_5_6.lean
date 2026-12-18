-- Prove2me | Theorems.hex_35.hex_81.Thm_EFXMultigraph_lemma_5_6
-- name    : EFXMultigraph.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:58.347272+00:00
-- url     : https://prove2.me/theorems/3581f44c-9d9b-563d-8f1d-62574e4e9350
-- title:
--   Lemma 5.6 — U1 creates a support pair, no new resentment, keeps height one, and repeated U1 terminates
-- statement:
--   Lemma 5.6 (arXiv:2606.18665v1, p. 16). Let $X$ be height-one and $i\to j$ with $b_{j,i}\cup A_j(X)\succ_jX_j=a_{j,i}$. After (U1), $(i,j)$ is a support pair, $j$ resents nobody, no new resent relation is created and the allocation remains height-one. Moreover, executing (U1) as long as possible terminates.
--
--   Differences from the source:
--   - encoding: executing (U1) as long as possible terminates → there is no infinite sequence of U1 steps starting from X; reason: termination of a nondeterministic process = no infinite run
-- source:
--   arXiv:2606.18665v1, Lemma 5.6, p. 16 (PDF 16)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 5.6 (arXiv:2606.18665v1, p. 16). Let `X` be height-one and `i → j` with
`b_{j,i} ∪ A_j(X) ≻_j X_j = a_{j,i}`. After update rule (U1), `(i, j)` is a support pair, `j` does
not resent anyone, no new resent relation is created, and the allocation remains height-one.
Moreover, executing (U1) as long as possible terminates (there is no infinite sequence of U1
updates starting from `X`). -/
theorem lemma_5_6 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (i j : Fin n) (hU1 : U1Applicable U X i j) :
    IsSupportPair U (updateU1 U X i j) i j ∧ (∀ y, ¬ Resents U (updateU1 U X i j) j y) ∧
    (∀ x y, Resents U (updateU1 U X i j) x y → Resents U X x y) ∧
    IsHeightOne U (updateU1 U X i j) ∧
    ∀ f : ℕ → Alloc n m, f 0 = X → ¬ ∀ s, U1Step U (f s) (f (s + 1)) := by sorry

end EFXMultigraph
