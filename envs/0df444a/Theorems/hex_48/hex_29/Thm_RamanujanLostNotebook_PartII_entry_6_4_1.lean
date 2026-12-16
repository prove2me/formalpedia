-- Prove2me | Theorems.hex_48.hex_29.Thm_RamanujanLostNotebook_PartII_entry_6_4_1
-- name    : RamanujanLostNotebook.PartII.entry_6_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:26:36.803169+00:00
-- url     : https://prove2.me/theorems/4829a4bc-abd9-41f9-bdbd-8b64c54ed836
-- title:
--   Cube-root filter 1
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: none. The identity is pt(a,q)+omega*pt(a,omega*q)+omega**2*pt(a,omega**2*q) = 0. All infinite families in this expression are summable or multipliable, as asserted in the conclusion.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.4.1, p. 130.

import Mathlib
import Definitions.hex_4e.hex_6a.Def_RamanujanLostNotebook_PartII_ch06_ch06PartialTheta

namespace RamanujanLostNotebook.PartII
theorem entry_6_4_1 (q a : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun k : ℕ => a ^ k * q ^ (k * (k + 1) / 2))) ∧
    (Summable (fun k : ℕ => a ^ k * ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) * q) ^ (k * (k + 1) / 2))) ∧
    (Summable (fun k : ℕ => a ^ k * (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) ^ 2) * q) ^ (k * (k + 1) / 2))) ∧
    ((((ch06PartialTheta a q) + ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) * (ch06PartialTheta a ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) * q)))) + (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) ^ 2) * (ch06PartialTheta a (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) ^ 2) * q)))) = 0) := by sorry
end RamanujanLostNotebook.PartII
