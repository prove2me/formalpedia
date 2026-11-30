-- Prove2me | Theorems.hex_0c.hex_bb.Thm_IDPDilation_proposition_23_entry_bound
-- name    : IDPDilation.proposition_23_entry_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:15.655727+00:00
-- url     : https://prove2.me/theorems/0cbb885d-2670-46cc-bee9-925d4ef2f048
-- title:
--   Proposition 23 of [Lig26]: with $\Gamma=\lfloor\sqrt\Delta\rfloor$ the columns $[i;i^2]$ have entries at most $\Delta$
-- statement:
--   Let $\Delta\ge0$ and $\Gamma=\lfloor\sqrt\Delta\rfloor$. For every $i\le\Gamma$,
--
--   $$i\le\Delta\qquad\text{and}\qquad i^2\le\Delta .$$
--
--   Hence the $2\times\Gamma$ matrix with columns $A_i=[i;\,i^2]$, $i\in[\Gamma]$, used in Proposition 23 of [Lig26] has all entries in $\{-\Delta,\dots,\Delta\}$, as the statement of that proposition requires.
--
--   **Formalization Note** $\lfloor\sqrt\Delta\rfloor$ is `Nat.sqrt Δ`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31, Proposition 23 ('there exists a constraint matrix A ∈ {−∆, −∆+1, ..., ∆}^{2×n}') and its proof: 'Let Γ = ⌊√∆⌋ ... We construct the 2 × Γ matrix A with columns A_i = [i; i^2]'.

import Mathlib

namespace IDPDilation

theorem proposition_23_entry_bound (Δ i : ℕ) (hi : i ≤ Nat.sqrt Δ) : i ≤ Δ ∧ i ^ 2 ≤ Δ := by sorry

end IDPDilation
