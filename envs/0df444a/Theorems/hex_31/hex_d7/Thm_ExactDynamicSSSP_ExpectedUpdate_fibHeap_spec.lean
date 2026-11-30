-- Prove2me | Theorems.hex_31.hex_d7.Thm_ExactDynamicSSSP_ExpectedUpdate_fibHeap_spec
-- name    : ExactDynamicSSSP.ExpectedUpdate.fibHeap_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:16:12.815121+00:00
-- url     : https://prove2.me/theorems/31d7ce22-c862-5a65-b5c9-fc5ff0a8ae0b
-- title:
--   Fibonacci heap: correctness and amortized actual work
-- statement:
--   The global container $C_{\rm main}$ is an indexed Fibonacci heap on the handles $\{0,\dots,n-1\}$ with keys in $[0,\infty]$; every operation returns its *actual work*. Let $N(h)$ denote the number of handles present in a heap $h$.
--
--   **Claim.** There are a predicate $\mathrm{Good}$ on heaps and a potential $\Phi\ge0$ such that:
--
--   1. the empty heap is good;
--   2. on a good heap with no present handle, $\Phi=0$ and delete-min returns "empty" at work $1$ without changing the heap;
--   3. inserting an absent handle $x$ with key $k$ gives a good heap in which exactly $x$ has become present with key $k$, and $\text{work}+\Phi_{\rm after}\le\Phi_{\rm before}+3$;
--   4. decreasing the key of a present handle $x$ to $k\le\mathrm{key}(x)$ gives a good heap with the same present handles and the key of $x$ replaced by $k$, and $\text{work}+\Phi_{\rm after}\le\Phi_{\rm before}+10$;
--   5. on a good heap with some present handle, delete-min returns a present handle $z$ of minimum key, the resulting heap is good, $z$ is no longer present, the keys are unchanged, and
--   $$\text{work}+\Phi_{\rm after}\le\Phi_{\rm before}+20\,\big(\lfloor\log_2N(h)\rfloor+1\big).$$
--
--   This is the standard potential analysis of Fibonacci heaps (Fredman–Tarjan), applied to the concrete heap with cut, cascading cut and consolidation. Since the heap starts and ends each update empty, it converts the amortized bounds into bounds on actual work.
--
--   **Formalization Note** $\mathrm{Good}$ and $\Phi$ are existentially quantified; the degree bound behind item 5 is part of the invariant.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §5 "Global queue" p. 7 and Appendix B.1 p. 16; Fredman–Tarjan, Fibonacci heaps and their uses in improved network optimization algorithms, J. ACM 34(3) 1987, §2–3 (potential argument and degree bound)

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Functional correctness and amortized actual work of the indexed Fibonacci heap: there is an
invariant `Good` (holding for the empty heap and preserved by the operations) and a potential
`Φ` (zero on a heap with no present handle) such that `insert` and `decrease-key` have constant
amortized work and `delete-min` returns a present handle of minimum key with amortized work
`O(1 + log N)`, `N` the number of present handles. -/
theorem fibHeap_spec :
    ∃ (Good : (n : ℕ) → FibHeap n → Prop) (Φ : (n : ℕ) → FibHeap n → ℕ),
      (∀ n, Good n FibHeap.empty) ∧
      (∀ n (h : FibHeap n), Good n h → (∀ x, h.present x = false) →
        Φ n h = 0 ∧ h.deleteMin = (h, none, 1)) ∧
      (∀ n (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞), Good n h → h.present x = false →
        Good n (h.insert x k).1 ∧ (h.insert x k).1.present = Function.update h.present x true ∧
        (h.insert x k).1.key = Function.update h.key x k ∧
        (h.insert x k).2 + Φ n (h.insert x k).1 ≤ Φ n h + 3) ∧
      (∀ n (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞), Good n h → h.present x = true → k ≤ h.key x →
        Good n (h.decreaseKey x k).1 ∧ (h.decreaseKey x k).1.present = h.present ∧
        (h.decreaseKey x k).1.key = Function.update h.key x k ∧
        (h.decreaseKey x k).2 + Φ n (h.decreaseKey x k).1 ≤ Φ n h + 10) ∧
      (∀ n (h : FibHeap n) (x : Fin n), Good n h → h.present x = true →
        ∃ z, h.deleteMin.2.1 = some z ∧ h.present z = true ∧
          (∀ y, h.present y = true → h.key z ≤ h.key y) ∧
          Good n h.deleteMin.1 ∧ h.deleteMin.1.present = Function.update h.present z false ∧
          h.deleteMin.1.key = h.key ∧
          h.deleteMin.2.2 + Φ n h.deleteMin.1 ≤
            Φ n h + 20 * (Nat.log 2 (Finset.univ.filter fun y => h.present y = true).card + 1)) := by
  sorry

end ExactDynamicSSSP.ExpectedUpdate
