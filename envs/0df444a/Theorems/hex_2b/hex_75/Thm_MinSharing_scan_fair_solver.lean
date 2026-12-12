-- Prove2me | Theorems.hex_2b.hex_75.Thm_MinSharing_scan_fair_solver
-- name    : MinSharing.scan_fair_solver
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:24:55.55034+00:00
-- url     : https://prove2.me/theorems/2b75c168-e0aa-566d-8881-4a9ca4005669
-- title:
--   Fairness feasibility and witness recovery on a bounded-sharing support
-- statement:
--   Fix $n\ge 2$, a fairness notion $F$ (EF or PROP) and a sharing bound $b$. A candidate $d$ consists of a valuation matrix $v$ and allowed edges $G$. Suppose each column is nonempty and
--   $$\sum_o(\deg_G(o)-1)\le b.$$
--   There is a scalar test which is positive exactly when a feasible $F$-fair allocation supported in $G$ exists. Whenever positive, an accompanying function returns such an allocation. An allocation need not use every edge.
--
--   With the candidate stream interface, the test and each queried entry of the witness have scan computations within the common cost bound of that interface. The test and witness functions are uniform across sources. Their computability bounds apply even off the promise.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, p.14, proof of Theorem 3.6(a), step 3. Fixed sharing cap and explicit scan interface for the support-restricted LP step.

import Definitions.hex_fa.hex_43.Def_MinSharing_Candidate

set_option autoImplicit false

namespace MinSharing
open Scan

theorem scan_fair_solver (n : ℕ) (hn : 2 ≤ n) (F : Fairness) (b : ℕ) :
    ∃ (ok : Candidate n → ℝ) (z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ),
    (∀ d, d.valid b → (0 < ok d ↔ ∃ y, d.fair F y) ∧ (0 < ok d → d.fair F (z d))) ∧
    ∀ {X L : Type} (S : Source X L) (T : X → ℕ) (D : X → Candidate n),
      Candidate.Readable S T D → Can S T (fun x => ok (D x)) ∧
      ∀ (i : Fin n) (j : ∀ x, Fin (D x).m), Can S T (fun x => ((j x).val : ℝ)) →
        Can S T (fun x => z (D x) i (j x)) := by sorry

end MinSharing
