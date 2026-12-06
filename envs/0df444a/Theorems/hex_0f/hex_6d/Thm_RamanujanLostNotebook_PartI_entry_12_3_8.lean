-- Prove2me | Theorems.hex_0f.hex_6d.Thm_RamanujanLostNotebook_PartI_entry_12_3_8
-- name    : RamanujanLostNotebook.PartI.entry_12_3_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:54.151027+00:00
-- url     : https://prove2.me/theorems/0f6d5217-5d19-40c8-93b1-c4c8a8b23cfb
-- title:
--   Sixth-root identity between two mock theta series
-- statement:
--   Let q,r be complex with |q|<1, and assume either q=r=0 or there is a complex z with Re(z)<0, q=exp(z), r=exp(z/6). Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k); thetaPsi(t)=∑_{k≥0}t^(k(k+1)/2). Assume ∀ n : ℕ, ((qPoch (r) (q) ((n + 1))) * (qPoch ((r ^ 5)) (q) (n))) ≠ 0; ∀ n : ℕ, (qPoch ((r ^ 3)) (q) ((n + 1))) ≠ 0; (qPochInf (q) (q)) ≠ 0. Put s0(n)=((q ^ (n ^ 2)) / ((qPoch (r) (q) ((n + 1))) * (qPoch ((r ^ 5)) (q) (n)))) (n∈ℕ); s1(n)=((q ^ ((n ^ 2) + n)) / ((qPoch ((r ^ 3)) (q) ((n + 1))) ^ 2)) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, S0 = (((1 / 2) + (((r ^ 2) / 2) * S1)) + (((thetaPsi (r)) ^ 2) / (2 * (qPochInf (q) (q))))). Differs from the printed source: for nonzero q the fractional powers are parameterized coherently by q=exp(z), r=exp(z/6), Re(z)<0; q=r=0 is included separately in the branch condition. Denominators are guarded explicitly and convergence is in the conclusion. This is our explicit interpretation of the branch convention. Use q=exp(z) and r=exp(z/6) with Re(z)<0, so every printed fractional power uses the same exponential parameter; also include q=r=0. No unrelated choice of a sixth root is allowed.
--
--   **Discrepancy from the printed source.** Differs from the printed source: for nonzero q the fractional powers are parameterized coherently by q=exp(z), r=exp(z/6), Re(z)<0; q=r=0 is included separately in the branch condition. Denominators are guarded explicitly and convergence is in the conclusion. This is our explicit interpretation of the branch convention. Use q=exp(z) and r=exp(z/6) with Re(z)<0, so every printed fractional power uses the same exponential parameter; also include q=r=0. No unrelated choice of a sixth root is allowed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.8, p. 271, eq. (12.3.18).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_8 (q r : ℂ) (hq : ‖q‖ < 1)
    (hbranch : (q = 0 ∧ r = 0) ∨
      ∃ z : ℂ, z.re < 0 ∧ q = Complex.exp z ∧ r = Complex.exp (z / 6))
    (hd0 : ∀ n : ℕ, ((qPoch (r) (q) ((n + 1))) * (qPoch ((r ^ 5)) (q) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, (qPoch ((r ^ 3)) (q) ((n + 1))) ≠ 0)
    (hd2 : (qPochInf (q) (q)) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (n ^ 2)) / ((qPoch (r) (q) ((n + 1))) * (qPoch ((r ^ 5)) (q) (n))))
    let s1 : ℕ → ℂ := fun n => ((q ^ ((n ^ 2) + n)) / ((qPoch ((r ^ 3)) (q) ((n + 1))) ^ 2))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = (((1 / 2) + (((r ^ 2) / 2) * (∑' n : ℕ, s1 n))) + (((thetaPsi (r)) ^ 2) / (2 * (qPochInf (q) (q))))) := by sorry
end RamanujanLostNotebook.PartI
