-- Prove2me | Theorems.hex_23.hex_b5.Thm_SignedSimplicialBrouwer_linearity_binom_ineq
-- name    : SignedSimplicialBrouwer.linearity_binom_ineq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:53:27.849872+00:00
-- url     : https://prove2.me/theorems/23b5bb95-6031-50fa-ba23-ba49b0bb1589
-- title:
--   Linearity binom ineq: Fundamental linearity counting inequality: for every integer c >= 0,
-- statement:
--   Fundamental linearity counting inequality: for every integer c >= 0,
--       2 * (c - 1) <= c * (c - 1)  (equivalently c - 1 <= C(c, 2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.linearity_binom_ineq` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L28-L39

theorem SignedSimplicialBrouwer.linearity_binom_ineq (c : Int) (hc : 0 ≤ c) :
    2 * (c - 1) ≤ c * (c - 1) := by sorry
