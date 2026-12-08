-- Prove2me | Theorems.hex_24.hex_62.Thm_LinTimeQEC_lemma_6_5
-- name    : LinTimeQEC.lemma_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:49.075063+00:00
-- url     : https://prove2.me/theorems/24623505-b16c-56e4-bb20-7af6c1ccdb61
-- title:
--   Lemma 6.5 (p. 40): the Erdős-Rényi mixture expands with probability 1 − O(1/D) (corrected: E_{D1,D2,p1,p} → E_{D1,D2,p1,p2})
-- statement:
--   There is a constant $c$ such that for all $D_1,D_2\in\mathbb N$ and $p_1,p_2\in[0,1]$, with $D=D_1+D_2$ and $E\sim E_{D_1,D_2,p_1,p_2}$: with probability at least $1-c/D$, simultaneously for all $A_1\subseteq Y_1$, $A_2\subseteq Y_2$ of sizes $t_1,t_2$, not both empty, $|N_{Z_2}(A_1\cup A_2)|\ge(1-\varepsilon_{t_1,t_2})(t_1p_1+t_2p_2)D_2$, and for all $B_1\subseteq Z_1$, $B_2\subseteq Z_2$ of sizes $t_1,t_2$, not both empty, $|N_{Y_2}(B_1\cup B_2)|\ge(1-\varepsilon_{t_1,t_2})(t_1p_1+t_2p_2)D_2$, where $\varepsilon_{t_1,t_2}=t_1p_1+t_2p_2+\sqrt{4(t_1+t_2)\log D/((t_1p_1+t_2p_2)D_2)}$.
--
--   Differences from the source:
--   - correction: E ∼ E_{D1,D2,p1,p} → E ∼ E_{D1,D2,p1,p2}; reason: typo: the statement’s ε uses p2 and the distribution is defined with p1, p2 on the same page
--   - reading: with probability 1 − O(1/D) → with probability ≥ 1 − c/D for one constant c independent of D1, D2, p1, p2; reason: the proof’s union bound gives Σ_{(t1,t2)≠(0,0)} D^{−(t1+t2)}-type sums bounded by an absolute constant over D
--   - reading: log D → natural logarithm; reason: the Chernoff step exp(−r²/2) = D^{−2(t1+t2)} needs it
--   - encoding: all sets A1, A2 (resp. B1, B2) → sets not both empty; reason: ε_{0,0} is 0/0 (undefined); the proof’s final union bound ranges over (t1, t2) ≠ (0, 0)
--   - reading: parameters p1, p2 left implicit → p1, p2 ∈ [0, 1] (every D1, D2 ∈ ℕ allowed); reason: p1, p2 are edge probabilities
-- source:
--   arXiv:2603.04543v2, Lemma 6.5, p. 40

import Mathlib
import Definitions.hex_9b.hex_02.Def_LinTimeQEC_Gadget

set_option autoImplicit false

namespace LinTimeQEC

/-- **Lemma 6.5** (arXiv:2603.04543v2, p. 40). Let `E ∼ E_{D1,D2,p1,p2}` and `D = D1 + D2`.
Then, with probability `1 − O(1/D)`, for all `A1 ⊆ Y1` and `A2 ⊆ Y2` (not both empty) of sizes
`t1`, `t2`, `|N_{Z2}(A1 ∪ A2)| ≥ (1 − ε_{t1,t2}) (t1 p1 + t2 p2) D2`, and the same bound holds
simultaneously for subsets `B1 ⊆ Z1`, `B2 ⊆ Z2` expanding into `Y2`. The `O(1/D)` is a universal
constant `c` over `D`. -/
theorem lemma_6_5 :
    ∃ c : ℝ, ∀ D1 D2 : ℕ, ∀ p1 p2 : ℝ, 0 ≤ p1 → p1 ≤ 1 → 0 ≤ p2 → p2 ≤ 1 →
      1 - c / (D1 + D2 : ℝ) ≤ erProb D1 D2 p1 p2 (fun E =>
        (∀ (A1 : Finset (Fin D1)) (A2 : Finset (Fin D2)), ¬ (A1 = ∅ ∧ A2 = ∅) →
          ((nbrZ2 E A1 A2).card : ℝ) ≥
            (1 - lemma65Eps (D1 + D2) D2 p1 p2 A1.card A2.card) *
              (A1.card * p1 + A2.card * p2) * D2) ∧
        (∀ (B1 : Finset (Fin D1)) (B2 : Finset (Fin D2)), ¬ (B1 = ∅ ∧ B2 = ∅) →
          ((nbrY2 E B1 B2).card : ℝ) ≥
            (1 - lemma65Eps (D1 + D2) D2 p1 p2 B1.card B2.card) *
              (B1.card * p1 + B2.card * p2) * D2)) := by sorry

end LinTimeQEC
