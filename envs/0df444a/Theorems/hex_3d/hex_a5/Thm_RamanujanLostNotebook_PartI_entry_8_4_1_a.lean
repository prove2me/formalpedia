-- Prove2me | Theorems.hex_3d.hex_a5.Thm_RamanujanLostNotebook_PartI_entry_8_4_1_a
-- name    : RamanujanLostNotebook.PartI.entry_8_4_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:04:02.655973+00:00
-- url     : https://prove2.me/theorems/3da561b3-7ec0-4855-b152-3bd6a7619278
-- title:
--   Alternating-root continued fraction product
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. For |q|<1 and primitive w, the depth-N continuants of 0+K(a_k/1), a_1=1, a_(2n)=-w*q^n, a_(2n+1)=-w^2*q^n (n>=1) have eventually nonzero denominator and their quotient tends to -w^2-w*(q;q^3)_infinity/(q^2;q^3)_infinity. Differs from the printed source: w=1 is excluded because the proof uses 1+w+w^2=0. At w=1,q=0, (8.4.2) equals 1 while (8.4.1) equals -2. This correction is ours. The independent pre-compile audit confirms the residual 3 at w=1,q=0 and the primitive-root repair: maximum regular-case residual 3.58e-90 at 90-digit precision, numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: w=1 is excluded because the proof uses 1+w+w^2=0. At w=1,q=0, (8.4.2) equals 1 while (8.4.1) equals -2. This correction is ours. The independent pre-compile audit confirms the residual 3 at w=1,q=0 and the primitive-root repair: maximum regular-case residual 3.58e-90 at 90-digit precision, numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.4.1, p. 213, eq. (8.4.2).

import Mathlib
import Definitions.hex_55.hex_b7.Def_RamanujanLostNotebook_PartI_ch08_ch08CF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_8_4_1_a (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    (∀ᶠ N : ℕ in Filter.atTop, (ch08CF (fun k : ℕ => if k = 1 then 1 else if k % 2 = 0 then -w * q ^ (k / 2) else -w ^ 2 * q ^ (k / 2)) (fun _ : ℕ => (1 : ℂ)) 0 N).2 ≠ 0) ∧
    Filter.Tendsto (fun N : ℕ => let c := ch08CF (fun k : ℕ => if k = 1 then 1 else if k % 2 = 0 then -w * q ^ (k / 2) else -w ^ 2 * q ^ (k / 2)) (fun _ : ℕ => (1 : ℂ)) 0 N; c.1 / c.2)
      Filter.atTop (nhds (-w ^ 2 - w * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3))) := by sorry
end RamanujanLostNotebook.PartI
