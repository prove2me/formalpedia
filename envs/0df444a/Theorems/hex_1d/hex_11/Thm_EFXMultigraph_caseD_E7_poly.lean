-- Prove2me | Theorems.hex_1d.hex_11.Thm_EFXMultigraph_caseD_E7_poly
-- name    : EFXMultigraph.caseD_E7_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:10.078334+00:00
-- url     : https://prove2.me/theorems/1d11a3f9-3e53-50e2-9c5e-b62896ef1c55
-- title:
--   Lemma E.7 in polynomial time
-- statement:
--   Let $X$ be a height-one allocation whose resent graph has a single non-trivial tree, with root $t$ (only $t$ resents anybody, and $t$ resents somebody). Suppose there is a non-resented agent $s \ne t$ such that
--
--   1. every resented agent $h$ satisfies $X_h \succ_h b_{h,t} \cup A_h(X)$ and $X_h \succ_h a_{h,s} \cup (A_h(X) \setminus E_{h,s})$;
--   2. $X_s \succeq_s a_{s,t} \cup D_s(X)$;
--   3. every non-resented agent $i \notin \{s,t\}$ satisfies $X_i \cap E_{i,t} = a_{i,t}$ or $X_i \cap E_{i,s} = a_{i,s}$.
--
--   Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   This is the algorithmic content of Lemma E.7, the dumping lemma used in the proofs of Lemmas E.8 and E.9.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the hypotheses are those of the milestone statement of Lemma E.7. This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Lemma E.7 (p. 49)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.7, polynomial-time form: under the hypotheses of Lemma E.7 (one non-trivial resent tree with root `t`, and a suitable non-resented agent `s`), a complete EFX allocation can be constructed in polynomial time. -/
theorem caseD_E7_poly :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ t s : Fin n, (∃ x, Resents U X t x) ∧ (∀ x y, Resents U X x y → x = t) ∧
        ¬ IsResented U X s ∧ s ≠ t ∧
        (∀ h, IsResented U X h →
          I.v h (U.b h t ∪ Aset U X h) < I.v h (X h) ∧
            I.v h (U.a h s ∪ (Aset U X h \ I.graph.Eij h s)) < I.v h (X h)) ∧
        I.v s (U.a s t ∪ Dset U X s) ≤ I.v s (X s) ∧
        (∀ i, ¬ IsResented U X i → i ≠ s → i ≠ t →
          Holds I.graph X i t (U.a i t) ∨ Holds I.graph X i s (U.a i s)) := by sorry

end EFXMultigraph
