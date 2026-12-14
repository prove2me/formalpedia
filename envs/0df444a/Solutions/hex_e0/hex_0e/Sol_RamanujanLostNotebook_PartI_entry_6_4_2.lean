-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:13:03.321512+00:00
-- url     : https://prove2.me/submissions/4dae215f-3248-4bdf-9a6f-02e96e7225db

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_17.hex_9e.Def_RNotes_P2M_PartI_entry_6_4_2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_4_2`

Title: Equivalence of two nonconstant-denominator fractions.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.4.2, p. 161, eq. (6.4.7).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped BigOperators Topology

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped BigOperators Topology
theorem solution (a b c q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hab : ‖b‖ < ‖a‖) (hc : ∀ k : ℕ, 1 + (c / a) * q ^ (k + 1) ≠ 0)
    (hG : ch6G (-b / a) (c / a) 0 q ≠ 0)
    (hD : c + a * ch6G (-b / (a * q)) (c / a) 0 q / ch6G (-b / a) (c / a) 0 q ≠ 0)
    (hleft : ch6RegularCF (fun _ => -a * b) (fun n => if n = 0 then a + c else a + b + c * q ^ n))
    (hright : ch6RegularCF (fun _ => b * c) (fun n => c - b + a / q ^ n)) :
    ∃ z : ℂ,
      ch6HasCF true 1 (fun _ => -a * b)
        (fun n => if n = 0 then a + c else a + b + c * q ^ n) z ∧
      ch6HasCF true 1 (fun _ => b * c) (fun n => c - b + a / q ^ n) z := by
  let x0 : ℂ := -b / (a * q)
  let γ : ℂ := c / a
  let c0 : ℂ := -b / a
  let G0 : ℂ := ch6G (-b/a) γ 0 q
  let G1 : ℂ := ch6G x0 γ 0 q
  let U : ℂ := qPochInf (-γ*q) q
  let K : ℂ := qPochhammerInfinity (-c0*q) q
  let κ : ℂ := K * (1 + c0)
  let z : ℂ := G0 / (a*G1 + c*G0)
  let u : ℕ → ℂ := fun _ => -a*b
  let d : ℕ → ℂ := fun n => if n = 0 then a + c else a + b + c*q^n
  let u' : ℕ → ℂ := fun _ => c0
  let d' : ℕ → ℂ := fun n => if n = 0 then 1 else 1 - x0*q + γ*q^n
  let u1 : ℕ → ℂ := fun n => 0*q^n - x0*γ*q^(2*n)
  let d1 : ℕ → ℂ := fun n => if n = 0 then 1 + x0*q else 1 + q^n*(x0*q + γ)
  let ur : ℕ → ℂ := fun _ => b*c
  let dr : ℕ → ℂ := fun n => c - b + a/q^n
  have hx0 : x0 * q = c0 := by
    simp only [x0, c0]
    field_simp [ha, hq0]
  have hc0 : ‖c0‖ < 1 := by
    simp only [c0]
    rw [norm_div, norm_neg]
    exact (div_lt_one (norm_pos_iff.mpr ha)).mpr hab
  have hK : K ≠ 0 := by
    simp only [K]
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_mul, norm_neg]
      nlinarith [norm_nonneg c0, norm_nonneg q, hc0, hq]
    · exact hq
  have hκ : κ ≠ 0 := by
    simp only [κ]
    refine mul_ne_zero hK ?_
    intro h
    have h1 : c0 = -1 := by linear_combination h
    rw [h1] at hc0
    norm_num at hc0
  have hU : U ≠ 0 := by
    simp only [U]
    apply qPochhammerInfinity_ne_zero
    · exact hq
    · intro n
      rw [qPochhammerFactor]
      have hpow : (-γ*q)*q^n = -γ*q^(n+1) := by rw [pow_succ']; ring
      rw [hpow]
      have := hc n
      intro h
      apply this
      linear_combination h
  have hden : a*G1 + c*G0 ≠ 0 := by
    have hG0 : G0 ≠ 0 := by simpa [G0] using hG
    have hD' : c + a * G1 / G0 ≠ 0 := by simpa [G0, G1, x0, γ] using hD
    intro h
    apply hD'
    have hmul : G0 * (c + a * G1 / G0) = 0 := by
      rw [show G0 * (c + a * G1 / G0) = a*G1 + c*G0 by field_simp [hG0]; ring]
      exact h
    exact (mul_eq_zero.mp hmul).resolve_left hG0
  -- Left equivalence transformation.
  have hMleft := ch6Continuants_equiv u d u' d' (fun _ => a) c
    (fun n => by simp only [u, u', c0]; field_simp [ha])
    (fun n => by
      simp only [d, d', Nat.succ_ne_zero, if_false, x0, γ]
      field_simp [ha, hq0]
      ring)
    (by simp [d, d'])
  -- Right equivalence transformation.
  have hMright := ch6Continuants_equiv ur dr u1 d1 (fun n => a / q^n) c
    (fun n => by
      simp only [ur, u1, x0, γ]
      field_simp [ha, hq0]
      ring)
    (fun n => by
      simp only [dr, d1, Nat.succ_ne_zero, if_false, x0, γ]
      field_simp [ha, hq0]
      ring)
    (by
      have hac : a * c0 = -b := by
        simp only [c0]; rw [mul_comm]; exact div_mul_cancel₀ (-b) ha
      show c - b + a / q^0 =
        a / q^0 * (if (0:ℕ) = 0 then 1 + x0*q else 1 + q^0*(x0*q + γ)) + c
      rw [if_pos rfl, pow_zero, div_one, hx0]
      linear_combination -hac)
  -- Extract the left continuant relations.
  have hAleft : ∀ n, (ch6Continuants u d n).1.2 =
      (∏ j ∈ Finset.range n, a) *
        (a * (ch6Continuants u' d' n).1.2 + c * (ch6Continuants u' d' n).2.2) :=
    fun n => (hMleft n).1
  have hBleft : ∀ n, (ch6Continuants u d n).2.2 =
      (∏ j ∈ Finset.range n, a) * (ch6Continuants u' d' n).2.2 :=
    fun n => (hMleft n).2.1
  -- Extract the right continuant relations.
  have hAright : ∀ n, (ch6Continuants ur dr n).1.2 =
      (∏ j ∈ Finset.range n, a / q^(j+1)) *
        (a * (ch6Continuants u1 d1 n).1.2 + c * (ch6Continuants u1 d1 n).2.2) := by
    intro n
    have h := (hMright n).1
    rwa [pow_zero, div_one] at h
  have hBright : ∀ n, (ch6Continuants ur dr n).2.2 =
      (∏ j ∈ Finset.range n, a / q^(j+1)) * (ch6Continuants u1 d1 n).2.2 :=
    fun n => (hMright n).2.1
  -- The tail recurrences.
  have hrecL : ∀ n, e642LeftTail x0 c0 γ q n =
      d' n * e642LeftTail x0 c0 γ q (n+1) + u' (n+1) * e642LeftTail x0 c0 γ q (n+2) := by
    intro n
    simpa only [d', u'] using
      e642LeftTail_rec x0 c0 γ q hq (by simpa only [γ] using hc) hx0 n
  have hrecR : ∀ n, e642RightTail x0 γ q n =
      d1 n * e642RightTail x0 γ q (n+1) + u1 (n+1) * e642RightTail x0 γ q (n+2) := by
    intro n
    simpa only [d1, u1] using
      e642RightTail_rec x0 γ q hq (by simpa only [γ] using hc) n
  -- The tail limits.
  have hT'L : Tendsto (e642LeftTail x0 c0 γ q) atTop (𝓝 K) :=
    e642LeftTail_lim x0 c0 γ q hq hq0 hc hx0 hc0
  have hT'R : Tendsto (e642RightTail x0 γ q) atTop (𝓝 1) :=
    e642RightTail_lim x0 γ q hq hc
  -- The summable coefficient errors for the left fraction.
  have hsumL : Summable (fun n => ‖d' (n+1) + c0 - 1‖ + ‖u' (n+1) - c0‖) := by
    have hsum_eq : (fun n => ‖d' (n+1) + c0 - 1‖ + ‖u' (n+1) - c0‖) =
        (fun n => ‖γ‖ * ‖q‖^(n+1)) := by
      funext n
      have h1 : d' (n+1) + c0 - 1 = γ * q^(n+1) := by
        simp only [d', Nat.succ_ne_zero, if_false, hx0]
        ring
      have h2 : u' (n+1) - c0 = 0 := by simp [u']
      rw [h1, h2, norm_mul, norm_pow, norm_zero, add_zero]
    rw [hsum_eq]
    have hgeom : Summable (fun n : ℕ => ‖q‖^(n+1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
    exact hgeom.mul_left ‖γ‖
  -- The summable coefficient errors for the right fraction.
  have hsumR : Summable (fun n => ‖d1 (n+1) + 0 - 1‖ + ‖u1 (n+1) - 0‖) := by
    have hgeom : Summable (fun n : ℕ => (‖x0*q + γ‖ + ‖x0*γ‖) * ‖q‖^(n+1)) := by
      have h : Summable (fun n : ℕ => ‖q‖^(n+1)) :=
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
      exact h.mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have h1 : d1 (n+1) + 0 - 1 = q^(n+1)*(x0*q + γ) := by
      simp only [d1, Nat.succ_ne_zero, if_false]
      ring
    have h2 : u1 (n+1) - 0 = -(x0*γ*q^(2*(n+1))) := by simp [u1]
    rw [h1, h2]
    simp only [norm_mul, norm_pow, norm_neg]
    have hqpow : ‖q‖^(2*(n+1)) ≤ ‖q‖^(n+1) := by
      apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
      omega
    have hC : ‖x0‖ * ‖γ‖ * ‖q‖^(2*(n+1)) ≤ ‖x0‖ * ‖γ‖ * ‖q‖^(n+1) :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    calc
      ‖q‖^(n+1) * ‖x0*q + γ‖ + ‖x0‖ * ‖γ‖ * ‖q‖^(2*(n+1))
          ≤ ‖q‖^(n+1) * ‖x0*q + γ‖ + ‖x0‖ * ‖γ‖ * ‖q‖^(n+1) :=
            add_le_add_right hC _
      _ = (‖x0*q + γ‖ + ‖x0‖ * ‖γ‖) * ‖q‖^(n+1) := by ring
  -- The individual limits for the left fraction.
  have hA' : Tendsto (fun n => (ch6Continuants u' d' n).1.2) atTop
      (𝓝 ((e642LeftTail x0 c0 γ q 0) / κ)) := by
    apply ch6_component_limit u' d' (fun n => (ch6Continuants u' d' n).1.2)
      (fun n => (ch6Continuants u' d' n).1.1) (e642LeftTail x0 c0 γ q) c0 K
      ((e642LeftTail x0 c0 γ q) 0)
    · exact hc0
    · exact hK
    · exact hT'L
    · intro n; simp [ch6Continuants]
    · intro n; simp [ch6Continuants]
    · intro n; exact (ch6_continuant_invariant u' d' (e642LeftTail x0 c0 γ q) hrecL n).1
    · exact hsumL
  have hB' : Tendsto (fun n => (ch6Continuants u' d' n).2.2) atTop
      (𝓝 ((e642LeftTail x0 c0 γ q 1) / κ)) := by
    apply ch6_component_limit u' d' (fun n => (ch6Continuants u' d' n).2.2)
      (fun n => (ch6Continuants u' d' n).2.1) (e642LeftTail x0 c0 γ q) c0 K
      ((e642LeftTail x0 c0 γ q) 1)
    · exact hc0
    · exact hK
    · exact hT'L
    · intro n; simp [ch6Continuants]
    · intro n; simp [ch6Continuants]
    · intro n; exact (ch6_continuant_invariant u' d' (e642LeftTail x0 c0 γ q) hrecL n).2
    · exact hsumL
  -- The individual limits for the right fraction.
  have hA1 : Tendsto (fun n => (ch6Continuants u1 d1 n).1.2) atTop
      (𝓝 (e642RightTail x0 γ q 0)) := by
    have h := ch6_component_limit u1 d1 (fun n => (ch6Continuants u1 d1 n).1.2)
      (fun n => (ch6Continuants u1 d1 n).1.1) (e642RightTail x0 γ q) 0 1
      (e642RightTail x0 γ q 0) (by norm_num) one_ne_zero hT'R
      (fun n => by simp [ch6Continuants]) (fun n => by simp [ch6Continuants])
      (fun n => (ch6_continuant_invariant u1 d1 (e642RightTail x0 γ q) hrecR n).1) hsumR
    rwa [add_zero, mul_one, div_one] at h
  have hB1 : Tendsto (fun n => (ch6Continuants u1 d1 n).2.2) atTop
      (𝓝 (e642RightTail x0 γ q 1)) := by
    have h := ch6_component_limit u1 d1 (fun n => (ch6Continuants u1 d1 n).2.2)
      (fun n => (ch6Continuants u1 d1 n).2.1) (e642RightTail x0 γ q) 0 1
      (e642RightTail x0 γ q 1) (by norm_num) one_ne_zero hT'R
      (fun n => by simp [ch6Continuants]) (fun n => by simp [ch6Continuants])
      (fun n => (ch6_continuant_invariant u1 d1 (e642RightTail x0 γ q) hrecR n).2) hsumR
    rwa [add_zero, mul_one, div_one] at h
  -- The tail values.
  have hT'0 : e642LeftTail x0 c0 γ q 0 = U * G1 := rfl
  have hT'1 : e642LeftTail x0 c0 γ q 1 = U * G0 := by
    show ch6P c0 (γ * q^0) 0 q = U * G0
    rw [pow_zero, mul_one]
    rfl
  have hT0 : e642RightTail x0 γ q 0 = U * G1 := rfl
  have hT1 : e642RightTail x0 γ q 1 = U * G0 := by
    show ch6P (x0 * q^(0+1)) (γ * q^0) 0 q = U * G0
    rw [zero_add, pow_one, pow_zero, mul_one, hx0]
    rfl
  rw [hT'0] at hA'
  rw [hT'1] at hB'
  rw [hT0] at hA1
  rw [hT1] at hB1
  have hPL : ∀ n, (∏ j ∈ Finset.range n, a) ≠ 0 :=
    fun n => Finset.prod_ne_zero_iff.mpr (fun _ _ => ha)
  have hPR : ∀ n, (∏ j ∈ Finset.range n, a / q^(j+1)) ≠ 0 :=
    fun n => Finset.prod_ne_zero_iff.mpr (fun j _ => div_ne_zero ha (pow_ne_zero _ hq0))
  -- left fraction
  have hAcL := (hA'.const_mul a).add (hB'.const_mul c)
  have hLne : a * (U*G1/κ) + c * (U*G0/κ) ≠ 0 := by
    rw [show a * (U*G1/κ) + c * (U*G0/κ) = U*(a*G1 + c*G0)/κ by ring]
    exact div_ne_zero (mul_ne_zero hU hden) hκ
  have hzL : (U*G0/κ) / (a * (U*G1/κ) + c * (U*G0/κ)) = z := by
    show (U*G0/κ) / (a * (U*G1/κ) + c * (U*G0/κ)) = G0 / (a*G1 + c*G0)
    rw [show a * (U*G1/κ) + c * (U*G0/κ) = U*(a*G1 + c*G0)/κ by ring,
      div_div_div_cancel_right₀ hκ, mul_div_mul_left _ _ hU]
  have hevL : ∀ᶠ n in atTop, (ch6Continuants u d n).1.2 ≠ 0 := by
    filter_upwards [hAcL.eventually_ne hLne] with n hn
    rw [hAleft n]
    exact mul_ne_zero (hPL n) hn
  have hlimL : Tendsto (fun n => (ch6Continuants u d n).2.2 / (ch6Continuants u d n).1.2)
      atTop (𝓝 z) := by
    have h := hB'.div hAcL hLne
    rw [hzL] at h
    refine h.congr (fun n => ?_)
    show (ch6Continuants u' d' n).2.2 /
        (a * (ch6Continuants u' d' n).1.2 + c * (ch6Continuants u' d' n).2.2) =
      (ch6Continuants u d n).2.2 / (ch6Continuants u d n).1.2
    rw [hAleft n, hBleft n]
    exact (mul_div_mul_left _ _ (hPL n)).symm
  -- right fraction
  have hAcR := (hA1.const_mul a).add (hB1.const_mul c)
  have hRne : a * (U*G1) + c * (U*G0) ≠ 0 := by
    rw [show a * (U*G1) + c * (U*G0) = U*(a*G1 + c*G0) by ring]
    exact mul_ne_zero hU hden
  have hzR : (U*G0) / (a * (U*G1) + c * (U*G0)) = z := by
    show (U*G0) / (a * (U*G1) + c * (U*G0)) = G0 / (a*G1 + c*G0)
    rw [show a * (U*G1) + c * (U*G0) = U*(a*G1 + c*G0) by ring,
      mul_div_mul_left _ _ hU]
  have hevR : ∀ᶠ n in atTop, (ch6Continuants ur dr n).1.2 ≠ 0 := by
    filter_upwards [hAcR.eventually_ne hRne] with n hn
    rw [hAright n]
    exact mul_ne_zero (hPR n) hn
  have hlimR : Tendsto (fun n => (ch6Continuants ur dr n).2.2 / (ch6Continuants ur dr n).1.2)
      atTop (𝓝 z) := by
    have h := hB1.div hAcR hRne
    rw [hzR] at h
    refine h.congr (fun n => ?_)
    show (ch6Continuants u1 d1 n).2.2 /
        (a * (ch6Continuants u1 d1 n).1.2 + c * (ch6Continuants u1 d1 n).2.2) =
      (ch6Continuants ur dr n).2.2 / (ch6Continuants ur dr n).1.2
    rw [hAright n, hBright n]
    exact (mul_div_mul_left _ _ (hPR n)).symm
  refine ⟨z, ?_, ?_⟩
  · show ch6HasCF true 1 u d z
    unfold ch6HasCF
    simp only [if_true, one_mul]
    exact ⟨hevL, hlimL⟩
  · show ch6HasCF true 1 ur dr z
    unfold ch6HasCF
    simp only [if_true, one_mul]
    exact ⟨hevR, hlimR⟩
