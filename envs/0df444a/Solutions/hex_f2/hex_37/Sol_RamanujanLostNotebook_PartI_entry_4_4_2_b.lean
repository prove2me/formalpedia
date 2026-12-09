-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:11:53.923479+00:00
-- url     : https://prove2.me/submissions/f0bbef0f-3cc6-4bb2-941c-91491bb0b20f

import Definitions.hex_87.hex_5e.Def_RNotesQseries_Chapter07_d2
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_2_b`

Title: Rogers–Ramanujan product b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.2, p. 87.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H` (`H q = 1 / (poch (q^2) (q^5) * poch (q^3) (q^5))`; also `Entry_3_2_2.entry_3_2_2`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `rrH` uses `q ^ (n ^ 2 + n)`, rnote `RNotes.PartI.Chapter03.H` uses `q ^ (n * (n + 1))`; see also `Entry_3_2_2.H_eq_upstream`. Difference: platform series use `q ^ (n ^ 2)` and `qPoch` while rnote uses `q ^ (n * n)` and `RNotes.Upstream.finiteQPochhammer`/`finiteQPoch` (upstream library abbreviations; agreement unchecked); `qPochInf` versus rnote `poch = RNotes.qPochhammerInfinity` (same product `∏' (1 - a * q ^ k)`).
Difference: extra conjuncts: `Summable` of the series, the product `≠ 0`, two `Multipliable` facts, and `qPoch q q j ≠ 0` for all `j`.
-/
namespace RamanujanLostNotebook.PartI

/-- Align the platform finite product with the recursive upstream symbol. -/
private theorem p322b_poch (a b : ℂ) (n : ℕ) :
    qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
  exact (RNotes.finiteQPoch_eq_prod_range a b n).symm

private theorem p322b_euler (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  calc
    qPoch q q n = RNotes.Upstream.finiteQPoch q q n :=
      p322b_poch q q n
    _ = RNotes.Upstream.finiteQPochhammer q n :=
      RNotesQseries.qPoch_q_eq_qPochhammer q n

private theorem p322b_inf (a b : ℂ) :
    qPochInf a b = RNotes.qPochhammerInfinity a b := by
  rfl

/-- The exponent n^2+n equals n(n+1), including at n=0. -/
private theorem p322b_H (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  have he : n ^ 2 + n = n * (n + 1) := by ring
  rw [p322b_euler, he]

/-- The platform summand is literally the summand of J(q,q). -/
private theorem p322b_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n) := by
  have he : (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n) =
      RNotesQseries.PartII.Ch07.rrJTerm q q := by
    funext n
    have hn : n ^ 2 + n = n + n * n := by ring
    rw [RNotesQseries.PartII.Ch07.rrJTerm_eq,
      p322b_euler, hn, pow_add]
  rw [he]
  exact RNotesQseries.PartII.Ch07.summable_rrJTerm q q hq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem RamanujanLostNotebook.PartI.entry_3_2_2_b (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n)) ∧
    ((((qPochInf (q ^ 2)) (q ^ 5)) * ((qPochInf (q ^ 3)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 3) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch q q j ≠ 0) ∧
    (rrH q = 1 / (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) := by
  have h2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hp2 : qPochInf (q ^ 2) (q ^ 5) ≠ 0 := by
    rw [p322b_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 5) h2 h5
  have hp3 : qPochInf (q ^ 3) (q ^ 5) ≠ 0 := by
    rw [p322b_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 3) (q ^ 5) h3 h5
  have hm2 : Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 2) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 2) (q ^ 5) h5).multipliable
  have hm3 : Multipliable (fun k : ℕ => 1 - (q ^ 3) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 3) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 3) (q ^ 5) h5).multipliable
  have hden : ∀ j : ℕ, qPoch q q j ≠ 0 := by
    intro j
    rw [p322b_poch]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq j
  refine ⟨p322b_summable q hq, mul_ne_zero hp2 hp3, hm2, hm3, hden, ?_⟩
  rw [p322b_H, p322b_inf (q ^ 2) (q ^ 5),
    p322b_inf (q ^ 3) (q ^ 5)]
  exact RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H q hq

end


section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_2_a`

Title: Rogers–Ramanujan product a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.2, p. 87.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G` (`G q = 1 / (poch q (q^5) * poch (q^4) (q^5))`; also the conjunction `Entry_3_2_2.entry_3_2_2`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `rrG` versus rnote `RNotes.PartI.Chapter03.G`; see also `Entry_3_2_2.G_eq_upstream`. Difference: platform series use `q ^ (n ^ 2)` and `qPoch` while rnote uses `q ^ (n * n)` and `RNotes.Upstream.finiteQPochhammer`/`finiteQPoch` (upstream library abbreviations; agreement unchecked); `qPochInf` versus rnote `poch = RNotes.qPochhammerInfinity` (same product `∏' (1 - a * q ^ k)`).
Difference: the node writes `q ^ 1` where rnote writes `q`.
Difference: extra conjuncts: `Summable` of the series, the product `≠ 0`, two `Multipliable` facts, and `qPoch q q j ≠ 0` for all `j`.
-/
namespace RamanujanLostNotebook.PartI

/-- Identify the platform's finite product with the upstream recursive
symbol, for arbitrary parameters. -/
private theorem p322a_poch (a b : ℂ) (n : ℕ) :
    qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
  exact (RNotes.finiteQPoch_eq_prod_range a b n).symm

/-- The two upstream finite symbols agree on the Euler denominator. -/
private theorem p322a_euler (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  calc
    qPoch q q n = RNotes.Upstream.finiteQPoch q q n :=
      p322a_poch q q n
    _ = RNotes.Upstream.finiteQPochhammer q n :=
      RNotesQseries.qPoch_q_eq_qPochhammer q n

/-- Both infinite-product definitions have the same factor family. -/
private theorem p322a_inf (a b : ℂ) :
    qPochInf a b = RNotes.qPochhammerInfinity a b := by
  rfl

private theorem p322a_G (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [p322a_euler, pow_two]

/-- Transfer the actual upstream summability theorem, not just the
totalized value of its infinite sum. -/
private theorem p322a_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n) := by
  have he : (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n) =
      RNotesQseries.PartII.Ch07.rrJTerm 1 q := by
    funext n
    rw [RNotesQseries.PartII.Ch07.rrJTerm_eq,
      p322a_euler, pow_two, one_pow, one_mul]
  rw [he]
  exact RNotesQseries.PartII.Ch07.summable_rrJTerm 1 q hq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem RamanujanLostNotebook.PartI.entry_3_2_2_a (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n)) ∧
    ((((qPochInf (q ^ 1)) (q ^ 5)) * ((qPochInf (q ^ 4)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 1) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 4) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch q q j ≠ 0) ∧
    (rrG q = 1 / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5))) := by
  have h1 : ‖q ^ 1‖ < 1 := by
    simpa only [pow_one] using hq
  have h4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hp1 : qPochInf (q ^ 1) (q ^ 5) ≠ 0 := by
    rw [p322a_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 1) (q ^ 5) h1 h5
  have hp4 : qPochInf (q ^ 4) (q ^ 5) ≠ 0 := by
    rw [p322a_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 4) (q ^ 5) h4 h5
  have hm1 : Multipliable (fun k : ℕ => 1 - (q ^ 1) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 1) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 1) (q ^ 5) h5).multipliable
  have hm4 : Multipliable (fun k : ℕ => 1 - (q ^ 4) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 4) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 4) (q ^ 5) h5).multipliable
  have hden : ∀ j : ℕ, qPoch q q j ≠ 0 := by
    intro j
    rw [p322a_poch]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq j
  refine ⟨p322a_summable q hq, mul_ne_zero hp1 hp4, hm1, hm4, hden, ?_⟩
  rw [p322a_G, p322a_inf (q ^ 1) (q ^ 5),
    p322a_inf (q ^ 4) (q ^ 5), pow_one]
  exact RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G q hq

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_2_b`

Title: Product-weighted H(q) as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04LambertTerm 5 3 1 q) (eulerF (q ^ 5) ^ 2 * (rrH q)) := by
  let P (k : ℕ) := RNotes.qPochhammerInfinity (q ^ k) (q ^ 5)
  have hp (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hP (k : ℕ) (hk : 0 < k) : P k ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (hp k hk) (hp 5 (by decide))
  have hG : rrG q = 1 / (P 1 * P 4) :=
    (entry_3_2_2_a q hq).2.2.2.2.2
  have hH : rrH q = 1 / (P 2 * P 3) :=
    (entry_3_2_2_b q hq).2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hG]
    exact div_ne_zero one_ne_zero
      (mul_ne_zero (hP 1 (by decide)) (hP 4 (by decide)))
  · rw [hH]
    exact div_ne_zero one_ne_zero
      (mul_ne_zero (hP 2 (by decide)) (hP 3 (by decide)))
  have h1 : q ≠ 1 := by
    rintro rfl
    simpa using hq
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h51 : q ^ 5 / q = q ^ 4 := by
    field_simp [hq0] <;> ring
  have h53 : q ^ 5 / q ^ 3 = q ^ 2 := by
    field_simp [hq0] <;> ring
  have h6 : q * q ^ 5 = q ^ 6 := by ring
  have hs : P 1 = (1 - q) * P 6 := by
    have ht : RNotes.qPochhammerInfinity q (q ^ 5) =
        (1 - q) * RNotes.qPochhammerInfinity (q * q ^ 5) (q ^ 5) := by
      simpa [RNotes.Upstream.finiteQPoch] using
        RNotes.qPochhammerInfinity_eq_finite_mul_shift
          q (q ^ 5) (hp 5 (by decide)) 1
    rw [h6] at ht
    simpa only [P, pow_one] using ht
  have hP1 : RNotes.qPochhammerInfinity q (q ^ 5) = P 1 := by
    simp [P]
  have hK := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    q (q ^ 5) (q ^ 3) hq0 (pow_ne_zero _ hq0) (hp 5 (by decide))
    (by rw [h6]; exact hp 6 (by decide))
    (by rw [h51]; exact hp 4 (by decide))
    (pow_ne_zero _ hq0) (hp 3 (by decide))
    (by rw [h53]; exact hp 2 (by decide)) h1
  have hv : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      q (q * q ^ 5) (q ^ 5) (q ^ 3) =
      (1 - q) * (P 5 ^ 2 / (P 2 * P 3)) := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show q * q ^ 5 / q = q ^ 5 by field_simp [hq0],
      show q ^ 5 / (q * q ^ 3) = q by field_simp [hq0] <;> ring,
      show q * q ^ 5 / (q * q ^ 3) = q ^ 2 by field_simp [hq0] <;> ring,
      h51, show q * q ^ 3 = q ^ 4 by ring, h6, hP1]
    change P 5 * P 5 * P 4 * P 1 / (P 6 * P 4 * P 3 * P 2) = _
    rw [hs]
    field_simp [hd, hP 6 (by decide), hP 4 (by decide),
      hP 2 (by decide), hP 3 (by decide)] <;> ring
  rw [hv] at hK
  have hc (w : ℂ) : (1 - q)⁻¹ * ((1 - q) * w) = w := by
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have htransfer (k : ℕ) (v : ℂ)
      (hh : HasSum
        (fun n : ℤ => (1 - q) / (1 - q * (q ^ 5) ^ n) * (q ^ k) ^ n)
        ((1 - q) * v)) :
      HasSum (ch04LambertTerm 5 k 1 q) v := by
    have h := hh.mul_left (1 - q)⁻¹
    rw [hc] at h
    apply h.congr_fun
    intro n
    unfold ch04LambertTerm
    have hn (j : ℕ) : q ^ ((j : ℤ) * n) = (q ^ j) ^ n := by
      rw [zpow_mul, zpow_natCast]
    rw [zpow_add₀ hq0, hn 5, hn k]
    simp only [Nat.cast_one, zpow_one]
    rw [mul_comm ((q ^ 5) ^ n) q]
    simp only [div_eq_mul_inv]
    calc
      _ = ((1 - q)⁻¹ * (1 - q)) *
          ((q ^ k) ^ n * (1 - q * (q ^ 5) ^ n)⁻¹) := by
        rw [inv_mul_cancel₀ hd, one_mul]
      _ = _ := by ac_rfl
  have hB := htransfer 3 _ hK
  have hE : eulerF (q ^ 5) = P 5 := by
    unfold P eulerF
    first
    | rfl
    | simp only [qPochInf, RNotes.qPochhammerInfinity,
        RNotes.qPochhammerFactor, pow_succ, mul_comm]
    | unfold RNotes.qPochhammerInfinity
      apply tprod_congr
      intro k
      simp [RNotes.qPochhammerFactor, pow_succ, mul_comm]
  have hvalue :
      P 5 ^ 2 / (P 2 * P 3) = eulerF (q ^ 5) ^ 2 * rrH q := by
    rw [hE, hH]
    simp only [div_eq_mul_inv, one_mul]
  simpa only [hvalue] using hB
