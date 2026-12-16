-- Prove2me | Theorems.hex_39.hex_bf.Thm_JezernikReineke2026_lemma_3_1
-- name    : JezernikReineke2026.lemma_3_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:55:38.864663+00:00
-- url     : https://prove2.me/theorems/39bfd44b-501e-51d4-bac3-7601d952be8c
-- title:
--   Lemma 3.1: expected number of subrepresentations is at most C_q^2 q^E(d,e), and asymptotic to it
-- statement:
--   For uniformly random T_1, ..., T_k in Mat_n(F_q) and d <= e <= n, the expected number of subrepresentations of dimension vector (d, e) is at most C_q^2 q^E(d,e). Moreover for every delta > 0 there is N such that it is at least (1 - delta) C_q^2 q^E(d,e) once d, e - d and n - e are all at least N.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.1, Lemma 3.1

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem lemma_3_1 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    (∀ n d e : ℕ, d ≤ e → e ≤ n →
      mean F k n (fun T => (numSubreps F T d e : ℝ)) ≤
        Cq (Fintype.card F) ^ 2 * (Fintype.card F : ℝ) ^ (Eform k n d e)) ∧
    ∀ δ > 0, ∃ N : ℕ, ∀ n d e : ℕ, d ≤ e → e ≤ n → N ≤ d → N ≤ e - d → N ≤ n - e →
      (1 - δ) * (Cq (Fintype.card F) ^ 2 * (Fintype.card F : ℝ) ^ (Eform k n d e)) ≤
        mean F k n (fun T => (numSubreps F T d e : ℝ)) := by
  sorry

end JezernikReineke2026
