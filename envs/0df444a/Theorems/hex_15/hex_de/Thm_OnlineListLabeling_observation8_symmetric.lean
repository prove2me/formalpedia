-- Prove2me | Theorems.hex_15.hex_de.Thm_OnlineListLabeling_observation8_symmetric
-- name    : OnlineListLabeling.observation8_symmetric
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:36:29.787663+00:00
-- url     : https://prove2.me/theorems/15dee4ba-7943-5fa0-830e-fe97a700f4eb
-- title:
--   Observation 8 — corrected canonical-layout symmetry
-- statement:
--   **False as stated in the paper.** For the stored-pivot recursive updater in §5.2, with the current total occupancy in the candidate formulas, both history independence and insertion/deletion symmetry fail.
--
--   **Corrected Lean statement.** The declaration gives history independence and insertion/deletion symmetry for canonical endpoint layout laws. Both endpoint layouts use the same item priorities, and each coupling records the smaller layout first.
--
--   ### Counterexample to the recursive updater in §5.2
--
--   Consider the hash-priority implementation where a visited node is rebuilt if its newly selected pivot differs from its stored pivot. If the pivot is retained, the updater descends only into the child containing the edited rank. The normalization in §5.1 uses the current **global** occupancy, so an edit can change the canonical candidate set in an unvisited child.
--
--   Take $m=256$ and $\varepsilon=0.17$, using base-two logarithms. The final items are $1,\ldots,129$. Compare two fixed insertion orders from empty.
--
--   - History A inserts all items except $64$, followed by $64$.
--   - History B inserts $1,\ldots,128$ except $64$, followed by $64$, then $129$.
--
--   Root pivot $64$ is eligible at sizes $128$ and $129$. There is positive probability that it has the lowest root priority among both candidate sets. When the root has pivot $64$, the left subtree has $64$ items. Its local candidates are ranks $30,\ldots,34$ at size $128$ and $31,\ldots,33$ at size $129$. Thus it can be internal at size $128$, and a fresh construction makes it a leaf at size $129$.
--
--   In history A, conditional on the final root pivot being $64$, its last insertion forces a full rebuild. The left child is a leaf, with one-based rank $16$ in zero-based slot $30$ under the draft’s even placement. In history B, on the positive-probability root event above, the last two inserts first rebuild at size $128$ and then retain root pivot $64$. If the left child at size $128$ selected local pivot $30$, also a positive-probability event, rank $16$ is in slot $32$. Inserting $129$ leaves the left child as it was. Hence the event “$64$ items in the left half and rank $16$ in slot $32$” has different probabilities for the same final set.
--
--   The same event separates the larger-layout marginals of an insertion at rank $129$ along history B and deletion at rank $129$ after history A. Thus the two histories also prevent a single symmetric coupling for the literal updater. The stored-pivot computation was checked by replaying the two fixed insertion sequences.
--
--   ### Formalization scope
--
--   Use the existing Lean declaration for the coupling of canonical layouts. To state the operational counterexample, model a stored tree and priorities keyed by item identity. A step changes the global occupancy, recomputes candidates only at visited nodes, and either rebuilds the node or keeps its pivot and edits one child. Sample the priority permutations once for the finite set of items used by both traces. The statement then compares the probabilities of the event above after the two traces. [Paper, §§5.1–5.2](https://arxiv.org/pdf/2203.02763v3#page=9)
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 11, Observation 8. https://arxiv.org/pdf/2203.02763v3#page=12

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem observation8_symmetric (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ A : HistoryIndependent m (denseCeiling m ε),
      A.symmetric ∧ Realizes A (fun n r => zenoLaw m n ε r) := by sorry

end OnlineListLabeling
