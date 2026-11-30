-- Prove2me | Theorems.hex_33.hex_17.Thm_RamanujanLiftTower136_Tower_label_normalization
-- name    : RamanujanLiftTower136.Tower.label_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:38:11.599284+00:00
-- url     : https://prove2.me/theorems/33174368-e352-5636-8f09-093eaad057b1
-- title:
--   Prop 7.2: exactly one of $\pm m$ is sign-normalized; lexicographic order is total; the label list is sorted without repetition
-- statement:
--   This formalizes the sign normalization and the lexicographic ordering of edge labels in Proposition 7.2.
--
--   **Setting.** A quaternion $x=\sum_{s=1}^8m_sB_s$ is recorded by its integer coordinate vector $m\in\mathbb Z^8$ in the fixed basis (7.3). The vector $m$ is *sign-normalized* when its first nonzero coordinate is positive. The lexicographic order compares vectors at their first differing coordinate.
--
--   **Statement.**
--
--   1. **Exactly one sign survives.** For every nonzero $m\in\mathbb Z^8$, exactly one of $m$ and $-m$ is sign-normalized.
--
--   2. **Signs correspond.** The coordinate map is odd: $\sum(-m_s)B_s=-\sum m_sB_s$. So the rule selects exactly one representative from each sign class $\{x,-x\}$.
--
--   3. **Lexicographic order.** The comparison `vectorLex` is a total order on $\mathbb Z^8$: it is total, transitive, and antisymmetric.
--
--   4. **Label list.** For every $p$, the platform's list `labels p` of surviving coordinate vectors is sorted lexicographically and has no repetitions. So "sorting the surviving coordinate vectors lexicographically fixes the edge-label ordering", and distinct labels are distinct vectors.
--
--   **Formalization Note** `positiveSign`, `vectorLex`, `fromCoordinates` and `labels` are the platform definitions; `labels p` is the merge sort of the filtered search box.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.1, Proposition 7.2: 'Enumerating equation (7.5), testing the exact equation nrd(x) = π, and retaining the sign for which the first nonzero m_s is positive produces d = p + 1 representatives for S_p ... Sorting the surviving coordinate vectors lexicographically fixes the edge-label ordering.'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem label_normalization :
    (∀ m : Fin 8 → ℤ, m ≠ 0 →
      (positiveSign m ∨ positiveSign (-m)) ∧ ¬ (positiveSign m ∧ positiveSign (-m))) ∧
    (∀ m : Fin 8 → ℤ, fromCoordinates (-m) = -fromCoordinates m) ∧
    (∀ m l : Fin 8 → ℤ, (vectorLex m l || vectorLex l m) = true) ∧
    (∀ m l n : Fin 8 → ℤ, vectorLex m l = true → vectorLex l n = true → vectorLex m n = true) ∧
    (∀ m l : Fin 8 → ℤ, vectorLex m l = true → vectorLex l m = true → m = l) ∧
    (∀ p : ℕ, (labels p).Pairwise (fun a b => vectorLex a b = true) ∧ (labels p).Nodup) := by sorry
end RamanujanLiftTower136.Tower
