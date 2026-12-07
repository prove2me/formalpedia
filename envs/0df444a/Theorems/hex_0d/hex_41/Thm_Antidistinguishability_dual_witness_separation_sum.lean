-- Prove2me | Theorems.hex_0d.hex_41.Thm_Antidistinguishability_dual_witness_separation_sum
-- name    : Antidistinguishability.dual_witness_separation_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:45:29.489789+00:00
-- url     : https://prove2.me/theorems/0d41d936-b8e3-55ea-8150-71d4b3a60175
-- title:
--   Dual Separation Soundness for Finite POVM Trace Sums
-- statement:
--   If every term $x$ in a finite list `terms : List Int` satisfies $0 \le x$, then their folded sum is nonnegative:
--
--   $$0 \;\le\; \mathrm{terms.foldl}\;\mathrm{Int.add}\;0.$$
--
--   In the SDP dual for quantum antidistinguishability, this certifies that $\mathrm{Tr}(H) = \sum_i \mathrm{Tr}(H M_i) \ge 0$ whenever $H \succeq 0$ on each $\mathrm{supp}(M_i) \subseteq |\psi_i\rangle^\perp$, excluding any antidistinguishing POVM when $\mathrm{Tr}(H) < 0$.
--
--   **Formalization Note** Structural induction on `List Int` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L249-L265

theorem Antidistinguishability.dual_witness_separation_sum (terms : List Int)
    (hnonneg : ∀ x ∈ terms, 0 ≤ x) :
    0 ≤ terms.foldl Int.add 0 := by sorry
