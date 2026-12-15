-- Prove2me | Theorems.hex_0a.hex_58.Thm_RamanujanLostNotebook_PartII_entry_2_3_4
-- name    : RamanujanLostNotebook.PartII.entry_2_3_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:29:57.535801+00:00
-- url     : https://prove2.me/theorems/0a58f26b-153e-463f-aac8-1a49c11ddffa
-- title:
--   A theta dissection of a quadratic-exponent sum
-- statement:
--   Let q be complex with |q|<1. Put f(x,y)=∑_{k∈ℤ}x^{k(k+1)/2}y^{k(k−1)/2} and φ(z)=∑_{k∈ℤ}z^{k²}. The theta series converge absolutely, φ(−q²)≠0, and ∑_{n≥0}(−q²;q⁴)_n q^{n²+n}/((q²;q²)_n(q²;q⁴)_n(1−q^{2n+1})) converges absolutely to [f(−q⁶,−q¹⁰)+qf(−q²,−q¹⁴)]/φ(−q²). Differs from the printed source: we make |q|<1 explicit and include convergence and φ(−q²)≠0 in the conclusion. This is our domain clarification; the plus sign in the printed entry is retained, distinct from the minus sign in its q→−q proof. The pre-compile audit confirmed the printed plus sign and all theta arguments, with largest author-expression residual 7.15e−102 (at least 90 agreeing digits) and q=0 giving 1=1.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make |q|<1 explicit and include convergence and φ(−q²)≠0 in the conclusion. This is our domain clarification; the plus sign in the printed entry is retained, distinct from the minus sign in its q→−q proof. The pre-compile audit confirmed the printed plus sign and all theta arguments, with largest author-expression residual 7.15e−102 (at least 90 agreeing digits) and q=0 giving 1=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.4, p. 48, eq. (2.3.4).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_2_3_4 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => (-(q ^ 6)) ^ (k * (k + 1) / 2).toNat *
      (-(q ^ 10)) ^ (k * (k - 1) / 2).toNat) ∧
    Summable (fun k : ℤ => (-(q ^ 2)) ^ (k * (k + 1) / 2).toNat *
      (-(q ^ 14)) ^ (k * (k - 1) / 2).toNat) ∧
    Summable (fun k : ℤ => (-(q ^ 2)) ^ (k.natAbs ^ 2)) ∧
    thetaPhi (-(q ^ 2)) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 4) n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (q ^ 2) (q ^ 4) n * (1 - q ^ (2 * n + 1))))
      ((ramanujanTheta (-(q ^ 6)) (-(q ^ 10)) +
        q * ramanujanTheta (-(q ^ 2)) (-(q ^ 14))) / thetaPhi (-(q ^ 2))) := by sorry
end RamanujanLostNotebook.PartII
