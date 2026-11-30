-- Prove2me | Theorems.hex_15.hex_22.Thm_IDPDilation_path_dual_treedepth
-- name    : IDPDilation.path_dual_treedepth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:44:29.820617+00:00
-- url     : https://prove2.me/theorems/1522790f-1ff9-584c-97f1-c982c27f39fb
-- title:
--   A matrix whose dual graph is a path on $k$ rows has dual treedepth at most $\lceil\log_2(k+1)\rceil$ (Ligthart, proof of Proposition 24)
-- statement:
--   Let $A$ be an integer matrix with $k$ rows such that two rows $i<i'$ with $i'\ge i+2$ never share a nonzero column; that is, the dual graph of $A$ (rows as vertices, adjacent when both are nonzero in a common column) is contained in the path $1-2-\cdots-k$. This holds for instance for 2-diagonal (bidiagonal) matrices such as the lower part of the gadget $A_N$. Then for every $d$ with $k<2^d$,
--
--   $$\operatorname{td}_D(A)\le d ,\qquad\text{in particular}\qquad\operatorname{td}_D(A)\le\lceil\log_2(k+1)\rceil .$$
--
--   In the proof of Proposition 24 of [Lig26] this bounds the dual treedepth of the diagonal blocks of the lower-bound construction (23), so that the whole constraint matrix has dual treedepth at most $d$.
--
--   **Formalization Note** Dual treedepth at most $d$ is the published recursive definition `IDPDilation.DualTDLe A d Finset.univ`. The hypothesis $k<2^d$ is equivalent to $d\ge\lceil\log_2(k+1)\rceil$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 32, proof of Proposition 24: 'Both of these 2-diagonal blocks have a dual treedepth of at most ⌈log m′⌉ (See, e.g. [32])' (cited as [Lig26] in the mission source).

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

theorem path_dual_treedepth {k : ℕ} {τ : Type} (A : Matrix (Fin k) τ ℤ)
    (hpath : ∀ i i' : Fin k, i.val + 2 ≤ i'.val → ∀ j, A i j = 0 ∨ A i' j = 0)
    (d : ℕ) (hk : k < 2 ^ d) : DualTDLe A d Finset.univ := by sorry

end IDPDilation
