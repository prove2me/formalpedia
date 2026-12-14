-- Prove2me | Theorems.hex_06.hex_c0.Thm_TCS500_Atlas_TCS7526_n1_obstruction
-- name    : TCS500.Atlas.TCS7526.n1_obstruction
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:44:10.558485+00:00
-- url     : https://prove2.me/theorems/06c0cad1-2560-5f86-992d-02cc01fbf5b7
-- title:
--   No exponential share bound at n = 1 (TCS-7526 boundary lemma)
-- statement:
--   For every real exponent $c>0$ there is no access structure on a single participant — a monotone family $\Gamma\subseteq 2^{[1]}$ with $\varnothing\notin\Gamma$ and $[1]\in\Gamma$ — such that every perfect one-bit scheme for $\Gamma$ has some share of cost $\log_2|\mathcal S_i|\ge 2^c$ bits. Since the only subsets of $[1]$ are $\varnothing$ and $[1]$, every admissible access structure is the trivial one, and the exponential share-size bound of the TCS-7526 card fails at $n=1$ for every positive exponent: at least two participants are needed before such a bound can hold. The statement is the $n=1$ instance of the negation of the parent card's inner claim.
--
--   **Formalization Note** Definitions are the published `Def_TCS500_B_Foundations`; `Access` encodes $\varnothing\notin\Gamma$, $[n]\in\Gamma$ and monotonicity; shares range over finite nonempty alphabets and perfect schemes are the distributional objects defined there.
-- source:
--   Boundary lemma for the TCS-7526 benchmark card (Václav Rozhoň / Michal Koucký, TCS500, https://vaclavrozhon.github.io/atlas/index.html#TCS-7526), derived from the card's formal statement Atlas500.B.tcs7526 and the published definitions; the complete Lean proof accompanies the submission.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

theorem TCS500.Atlas.TCS7526.n1_obstruction :
    ∀ c : ℝ, 0 < c → ¬(∃ G : Finset (Fin 1) → Prop, @Atlas500.B.Access 1 G ∧
      ∀ s, Atlas500.B.Perfect G s → ∃ i, (2:ℝ)^c ≤ Atlas500.B.logtwo (s i)) := by sorry
