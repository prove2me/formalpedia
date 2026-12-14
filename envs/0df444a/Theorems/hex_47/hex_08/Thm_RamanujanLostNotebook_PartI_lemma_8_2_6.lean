-- Prove2me | Theorems.hex_47.hex_08.Thm_RamanujanLostNotebook_PartI_lemma_8_2_6
-- name    : RamanujanLostNotebook.PartI.lemma_8_2_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:03:56.818713+00:00
-- url     : https://prove2.me/theorems/4708dc1a-a189-49c0-b2b8-8c9e5cfb174f
-- title:
--   Companion cubic-root q-series product
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. For |q|<1 and either primitive cube root w, both series S0,S1 with terms (-w)^n*q^(n(n+1)/2) and the same term times q^n, divided by (q;q)_n*(w^2q;q)_n, converge absolutely; -w*(S0+w*S1)/(wq;q)_infinity equals (q;q^3)_infinity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.6, p. 206, eq. (8.2.17).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_8_2_6 (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    Summable (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) ∧ Summable (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) ∧
    -w / qPochInf (w * q) q * ((∑' n : ℕ, (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) n) + w * (∑' n : ℕ, (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) n)) = qPochInf q (q ^ 3) := by sorry
end RamanujanLostNotebook.PartI
