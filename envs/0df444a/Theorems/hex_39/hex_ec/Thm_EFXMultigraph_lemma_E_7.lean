-- Prove2me | Theorems.hex_39.hex_ec.Thm_EFXMultigraph_lemma_E_7
-- name    : EFXMultigraph.lemma_E_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:08.331143+00:00
-- url     : https://prove2.me/theorems/39eca639-3633-5ea4-bc7b-4a5428d212ff
-- title:
--   Lemma E.7 — one non-trivial tree with root t and a non-resented s satisfying the three conditions admits complete EFX
-- statement:
--   Lemma E.7 (arXiv:2606.18665v1, p. 49). Suppose $X$ is height-one and its resent graph has only one non-trivial tree, with root $t$. Suppose a non-resented $s\ne t$ satisfies: (1) every resented $h$ has $X_h\succ_hb_{h,t}\cup A_h(X)$ and $X_h\succ_ha_{h,s}\cup(A_h(X)\setminus E_{h,s})$; (2) $X_s\succeq_sa_{s,t}\cup D_s(X)$; (3) every non-resented $i\notin\{s,t\}$ has $X_i\cap E_{i,t}=a_{i,t}$ or $X_i\cap E_{i,s}=a_{i,s}$. Then there exists a complete EFX allocation.
--
--   Differences from the source:
--   - encoding: only one non-trivial tree, with root t → t resents somebody and only t resents anybody; reason: in a height-one allocation the non-trivial trees are the stars of the agents that resent somebody
-- source:
--   arXiv:2606.18665v1, Lemma E.7, p. 49 (PDF 49)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.7 (arXiv:2606.18665v1, p. 49). Suppose `X` is height-one and its resent graph has only
one non-trivial tree, with root `t` (only `t` resents anybody). Suppose there is a non-resented
agent `s ≠ t` such that:
1. every resented agent `h` has `X_h ≻_h b_{h,t} ∪ A_h(X)` and `X_h ≻_h a_{h,s} ∪ (A_h(X) \ E_{h,s})`;
2. `X_s ⪰_s a_{s,t} ∪ D_s(X)`;
3. every non-resented agent `i ∉ {s, t}` has `X_i ∩ E_{i,t} = a_{i,t}` or `X_i ∩ E_{i,s} = a_{i,s}`.
Then there exists a complete EFX allocation. -/
theorem lemma_E_7 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsHeightOne U X) (t s : Fin n)
    (ht : ∃ x, Resents U X t x) (honly : ∀ x y, Resents U X x y → x = t)
    (hs : ¬ IsResented U X s) (hst : s ≠ t)
    (h1 : ∀ h, IsResented U X h →
      I.v h (U.b h t ∪ Aset U X h) < I.v h (X h) ∧
        I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) < I.v h (X h))
    (h2 : I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s))
    (h3 : ∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
      Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s)) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by sorry

end EFXMultigraph
