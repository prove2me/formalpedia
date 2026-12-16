-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.lemma_5_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:34:57.124992+00:00
-- url     : https://prove2.me/submissions/d37d8702-91ea-47df-ab7a-01ef6e87ddf5

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_57.hex_ba.Def_RNotes_PartII_Chapter07_Entry_7_2_2_Durfee
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.lemma_5_3_2`

Title: A q-Gauss limiting sum.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Lemma 5.3.2, p. 100.
Follows from: only in part, from `RNotes.PartII.Chapter07.Entry_7_2_2.durfee`. rnote proves the same identity in the shifted parametrization b = a/q: `Entry_7_2_2.durfee` (norm q < 1, (b q;q)_n <> 0 for all n) says sum b^n q^(n^2)/((q;q)_n (bq;q)_n) = ((bq;q)_inf)^-1, with `Entry_7_2_2.durfee_summable` for summability. Putting b q = a gives b^n q^(n^2) = a^n q^(n(n-1)), which is the node's summand a^n q^(n(n-1))/((a;q)_n (q;q)_n) and value 1/(a;q)_inf. The
nonvanishing of (a;q)_n follows from norm a < 1 and norm q < 1. The node's natural-number exponent n*(n-1) is fine (n=0 gives q^0). Not covered by the rnote statement as written: q = 0 (needs b = a/q), where the node's series is 1 + a/(1-a) = 1/(1-a) = 1/(a;0)_inf (checked by hand), so the case is trivial but not stated.
Difference: rnote parametrizes by b with a = b*q, so applying it needs q <> 0 and the substitution b = a/q; the node is stated directly in a.
Difference: rnote assumes nonvanishing of every finite (bq;q)_n as a hypothesis; the node assumes norm a < 1 (which implies it).
Difference: rnote's `durfee` is a tsum equality; summability is the separate `durfee_summable`.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    HasSum (fun n : ℕ => a ^ n * q ^ (n * (n - 1)) / (qPoch a q n * qPoch q q n))
      (1 / qPochInf a q) := by
  by_cases hq0 : q = 0
  · subst q
    have hqPoch_a : ∀ n : ℕ, qPoch a 0 n = if n = 0 then 1 else 1 - a := by
      intro n
      induction n with
      | zero => simp [qPoch]
      | succ n ih =>
          rw [qPoch, Finset.prod_range_succ]
          simp only [qPoch] at ih
          rw [ih]
          cases n with
          | zero => simp
          | succ m => simp
    have hqPoch_q : ∀ n : ℕ, qPoch 0 0 n = 1 := by
      intro n
      simp [qPoch]
    have hqInf0 : qPochInf a 0 = 1 - a := by
      unfold qPochInf
      rw [tprod_eq_prod (s := {0})]
      · simp
      · intro n hn
        simp at hn
        simp [zero_pow hn]
    have h1ma : (1 - a) ≠ 0 := by
      intro h
      have ha1 : a = 1 := by linear_combination -h
      rw [ha1, norm_one] at ha
      exact lt_irrefl 1 ha
    have hfn : ∀ n : ℕ,
        a ^ n * 0 ^ (n * (n - 1)) / (qPoch a 0 n * qPoch 0 0 n) =
          if n = 0 then 1 else if n = 1 then a / (1 - a) else 0 := by
      intro n
      rw [hqPoch_a, hqPoch_q]
      by_cases hn0 : n = 0
      · subst n
        simp
      · by_cases hn1 : n = 1
        · subst n
          simp [hn0]
        · have hnpos : n * (n - 1) ≠ 0 := by
            have hn0' : n ≠ 0 := by omega
            have hnm1 : n - 1 ≠ 0 := by omega
            exact mul_ne_zero hn0' hnm1
          simp [hn0, hn1, zero_pow hnpos]
    have hsupp : Summable (fun n : ℕ => a ^ n * 0 ^ (n * (n - 1)) /
        (qPoch a 0 n * qPoch 0 0 n)) := by
      refine summable_of_hasFiniteSupport
        (((Set.finite_singleton (1 : ℕ)).insert 0).subset ?_)
      intro n hn
      simp only [Function.mem_support, Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
      by_cases hn0 : n = 0
      · exact Or.inl hn0
      · by_cases hn1 : n = 1
        · exact Or.inr hn1
        · exfalso
          apply hn
          rw [hfn]
          simp [hn0, hn1]
    have hsum01 : Finset.sum ({0, 1} : Finset ℕ)
        (fun n : ℕ => a ^ n * 0 ^ (n * (n - 1)) / (qPoch a 0 n * qPoch 0 0 n)) =
        1 / (1 - a) := by
      simp [hfn]
      field_simp [h1ma]
      ring
    have htsum : (∑' n : ℕ, a ^ n * 0 ^ (n * (n - 1)) /
        (qPoch a 0 n * qPoch 0 0 n)) = 1 / qPochInf a 0 := by
      rw [hqInf0, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
      · exact hsum01
      · intro n hn
        rw [hfn]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        split_ifs with hn0 hn1
        · exact (hn.1 hn0).elim
        · exact (hn.2 hn1).elim
        · rfl
    have hhas := hsupp.hasSum
    rwa [htsum] at hhas
  · have hbq : (a / q) * q = a := by
      field_simp [hq0]
    have hb : ∀ n : ℕ, RNotes.Upstream.finiteQPoch ((a / q) * q) q n ≠ 0 := by
      intro n
      rw [hbq]
      apply RNotes.finiteQPoch_ne_zero_of_factors
      intro k
      rw [RNotes.qPochhammerFactor]
      apply sub_ne_zero.mpr
      intro h
      have h' : a * q ^ k = 1 := h.symm
      have hlt : ‖a * q ^ k‖ < 1 := by
        rw [norm_mul, norm_pow]
        have hqk_le : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        have hle : ‖a‖ * ‖q‖ ^ k ≤ ‖a‖ := by
          simpa using mul_le_mul_of_nonneg_left hqk_le (norm_nonneg a)
        exact lt_of_le_of_lt hle ha
      rw [h'] at hlt
      norm_num at hlt
    have hsumR : Summable (fun n : ℕ => (a / q) ^ n * q ^ (n ^ 2) /
        (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch ((a / q) * q) q n)) :=
      RNotes.PartII.Chapter07.Entry_7_2_2.durfee_summable (a / q) q hq hb
    have hidR := RNotes.PartII.Chapter07.Entry_7_2_2.durfee (a / q) q hq hb
    have hterm : (fun n : ℕ => (a / q) ^ n * q ^ (n ^ 2) /
        (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch ((a / q) * q) q n))
        = fun n : ℕ => a ^ n * q ^ (n * (n - 1)) /
            (qPoch a q n * qPoch q q n) := by
      funext n
      rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch, hbq]
      rw [mul_comm (RNotes.Upstream.finiteQPoch q q n) (RNotes.Upstream.finiteQPoch a q n)]
      congr 1
      have hpow : q ^ (n ^ 2) = q ^ (n * (n - 1)) * q ^ n := by
        rw [← pow_add]
        congr 1
        cases n with
        | zero => simp
        | succ m => simp; ring
      rw [hpow, div_pow]
      field_simp [hq0]
    have hsumNode : Summable (fun n : ℕ => a ^ n * q ^ (n * (n - 1)) /
        (qPoch a q n * qPoch q q n)) := by
      rw [← hterm]
      exact hsumR
    have hval : (∑' n : ℕ, a ^ n * q ^ (n * (n - 1)) /
        (qPoch a q n * qPoch q q n)) = 1 / qPochInf a q := by
      rw [← hterm]
      rw [hidR, hbq, one_div]
      rfl
    simpa [hval] using hsumNode.hasSum
