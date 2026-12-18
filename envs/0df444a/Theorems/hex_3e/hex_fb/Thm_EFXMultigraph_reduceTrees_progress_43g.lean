-- Prove2me | Theorems.hex_3e.hex_fb.Thm_EFXMultigraph_reduceTrees_progress_43g
-- name    : EFXMultigraph.reduceTrees_progress_43g
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:55:41.975771+00:00
-- url     : https://prove2.me/theorems/3efb6500-657a-586a-95fe-3e3c4a27adc8
-- title:
--   Reduce Trees progress under generalized Lemma 4.3 hypotheses
-- statement:
--   Under the hypotheses of the generalized Lemma 4.3 (`lemma_4_3g`): $X$ basic, $H,G,\{h_0\}$ a partition of the agents, $p\in H$, (1) for every agent $r\notin H$, if $H\setminus\{p\}\neq\emptyset$, some maximizer $i\in\arg\max_{\ell\in H\setminus\{p\}} v_r(a_{r,\ell})$ satisfies $X_i\cap a_{i,r}=\emptyset$ **or** $X_i\cap a_{r,i}=\emptyset$, (2) $X_p\in\{a_{p,h_0},b_{h_0,p}\}$ and $p$ resents nobody, (3) $h_0$ non-resented, (4) every agent outside $H$ holds exactly one unit bundle. Then Reduce Trees cannot get stuck: in every partial execution of $\mathrm{Reduce\ Trees}(X,h_0)$ whose current tree still has height more than one, a BreakTree step (Algorithm 2) can be executed, i.e. a critical path exists and $\mathrm{Choose}$ has a value.
-- source:
--   arXiv:2606.18665v1, Lemma 4.3 and Algorithms 2-3, pp. 12-14; Appendix B

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Under the (generalized, see `lemma_4_3g`) hypotheses of Lemma 4.3 (arXiv:2606.18665v1, pp. 13–14), Reduce Trees cannot get
stuck: in every partial execution of `Reduce Trees(X, h0)` whose current tree still has height more
than one, `BreakTree` can be executed (a critical path exists and `Choose` has a value). -/
theorem reduceTrees_progress_43g {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (H : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ H)
    (p : Fin n) (hp : p ∈ H)
    (h1 : ∀ r, r ∉ H → (H.erase p).Nonempty → ∃ i ∈ H.erase p,
      (∀ l ∈ H.erase p, I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧ (Disjoint (X i) (U.a i r) ∨ Disjoint (X i) (U.a r i)))
    (h2 : (X p = U.a p h0 ∨ X p = U.b h0 p) ∧ ∀ y, ¬ Resents U X p y)
    (h3 : ¬ IsResented U X h0)
    (h4 : ∀ x, x ∉ H → HoldsExactlyOneUnit U X x)
    (len : ℕ) (Xs : ℕ → Alloc n m) (roots : ℕ → Fin n)
    (hpre : ReduceTreesPrefix U X h0 len Xs roots)
    (hH : TreeHeightGtOne U (Xs len) (roots len)) :
    ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j := by sorry

end EFXMultigraph
