-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_6_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:13:21.591703+00:00
-- url     : https://prove2.me/submissions/fd0b6f68-a063-4e9b-94ed-ce905e67c964

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Theorems.hex_0a.hex_9c.Thm_RamanujanLostNotebook_PartI_lemma_6_2_2_i
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Theorems.hex_23.hex_a7.Thm_RamanujanLostNotebook_PartI_lemma_6_4_1_i
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Theorems.hex_18.hex_49.Thm_RamanujanLostNotebook_PartI_lemma_6_4_1_ii
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_ff.hex_02.Def_RNotes_P2M_PartI_theorem_6_4_1_aux
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_6_4_1`

Title: Third G-ratio representation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Theorem 6.4.1, p. 160, eq. (6.4.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators
theorem solution (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G a b l q ≠ 0) (hreg : ch6RegularCF (fun n => a * q + l * q ^ n) (fun n => if n = 0 then 1 else 1 - a * q + b * q ^ n)) (hasmall : ‖a * q‖ < 1) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term (a * q) b (l * q) q) ∧
    ch6HasCF true 1 (fun n => a * q + l * q ^ n) (fun n => if n = 0 then 1 else 1 - a * q + b * q ^ n) (ch6G (a * q) b (l * q) q / ch6G a b l q) := by
  refine ⟨(lemma_6_2_2_i a b l q hq hb).1, (lemma_6_2_2_i (a*q) b (l*q) q hq hb).1, ?_⟩
  let c : ℂ := a * q
  let u : ℕ → ℂ := fun n => a * q + l * q^n
  let d : ℕ → ℂ := fun n => if n = 0 then 1 else 1 - a * q + b * q^n
  let T : ℕ → ℂ := fun n => if n = 0 then ch6P a b l q else ch6P c (b * q^(n-1)) (l * q^n) q
  have hc : ‖c‖ < 1 := by simpa [c] using hasmall
  have hT0 : T 0 = ch6P a b l q := by simp [T]
  have hTsucc : ∀ n, T (n+1) = ch6P c (b * q^n) (l * q^(n+1)) q := by
    intro n
    simp [T]
  have hrec : ∀ n, T n = d n * T (n+1) + u (n+1) * T (n+2) := by
    intro n
    cases n with
    | zero =>
      rw [hT0, hTsucc 0, hTsucc 1]
      have h := (lemma_6_4_1_i a b l q hq hb).2
      simpa [c, d, u] using h
    | succ m =>
      rw [hTsucc m, hTsucc (m+1), hTsucc (m+2)]
      have hb' : ∀ k : ℕ, 1 + (b*q^m) * q^(k+1) ≠ 0 := by
        intro k
        have h := hb (m+k)
        have he : (b*q^m)*q^(k+1) = b*q^(m+k+1) := by
          rw [show m+k+1 = m + (k+1) by omega, pow_add]
          ring
        rwa [he]
      have h := (lemma_6_4_1_ii a (b*q^m) (l*q^(m+1)) q hq hb').2
      have hp1 : (b*q^m)*q = b*q^(m+1) := by rw [pow_succ']; ring
      have hp2 : (l*q^(m+1))*q = l*q^(m+2) := by rw [pow_succ']; ring
      have hp3 : (b*q^m)*q^2 = b*q^(m+2) := by rw [pow_add]; ring
      have hp4 : (l*q^(m+1))*q^2 = l*q^(m+3) := by rw [pow_add]; ring
      rw [hp1, hp2, hp3, hp4] at h
      simpa [c, d, u] using h
  have hTlim : Tendsto T atTop (𝓝 (qPochhammerInfinity (-c*q) q)) := by
    have h := ch641_tail_limit a b l q hq hb hasmall
    have hshift : Tendsto (fun n : ℕ => T (n+1)) atTop (𝓝 (qPochhammerInfinity (-c*q) q)) := by
      have heq : (fun n : ℕ => T (n+1)) =
          (fun n : ℕ => ch6P (a*q) (b*q^n) (l*q^(n+1)) q) := by
        funext n
        rw [hTsucc]
      rw [heq]
      simpa [c] using h
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  have hK : qPochhammerInfinity (-c*q) q ≠ 0 := by
    have hcnq : ‖-c*q‖ < 1 := by
      rw [norm_mul, norm_neg]
      nlinarith [hc, hq, norm_nonneg c, norm_nonneg q]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one (-c*q) q hcnq hq
  have h1c : 1 + c ≠ 0 := by
    intro h
    have hc1 : c = -1 := by linear_combination h
    have : ‖c‖ = 1 := by rw [hc1, norm_neg, norm_one]
    linarith
  have hsumcoef : Summable (fun n : ℕ => ‖d (n+1) + c - 1‖ + ‖u (n+1) - c‖) := by
    have h : (fun n : ℕ => ‖d (n+1) + c - 1‖ + ‖u (n+1) - c‖) =
        (fun n : ℕ => (‖b‖ + ‖l‖) * ‖q‖^(n+1)) := by
      funext n
      have hd : d (n+1) = 1 - c + b*q^(n+1) := by
        dsimp [d, c]
      have hu : u (n+1) = c + l*q^(n+1) := by
        dsimp [u, c]
      rw [hd, hu]
      have h1 : 1 - c + b*q^(n+1) + c - 1 = b*q^(n+1) := by ring
      have h2 : c + l*q^(n+1) - c = l*q^(n+1) := by ring
      rw [h1, h2]
      simp only [norm_mul, norm_pow]
      ring
    rw [h]
    have hq1 : Summable (fun n : ℕ => ‖q‖^(n+1)) := by
      have h := summable_geometric_of_lt_one (norm_nonneg q) hq
      exact (summable_nat_add_iff 1).mpr h
    exact hq1.mul_left (‖b‖ + ‖l‖)
  have hA : Tendsto (fun n : ℕ => (ch6Continuants u d n).1.2) atTop
      (𝓝 (T 0 / (qPochhammerInfinity (-c*q) q * (1+c)))) := by
    apply ch6_component_limit u d (fun n => (ch6Continuants u d n).1.2)
      (fun n => (ch6Continuants u d n).1.1) T c (qPochhammerInfinity (-c*q) q) (T 0)
    · exact hc
    · exact hK
    · exact hTlim
    · intro n; simp [ch6Continuants]
    · intro n; simp [ch6Continuants]
    · intro n; exact (ch6_continuant_invariant u d T hrec n).1
    · exact hsumcoef
  have hB : Tendsto (fun n : ℕ => (ch6Continuants u d n).2.2) atTop
      (𝓝 (T 1 / (qPochhammerInfinity (-c*q) q * (1+c)))) := by
    apply ch6_component_limit u d (fun n => (ch6Continuants u d n).2.2)
      (fun n => (ch6Continuants u d n).2.1) T c (qPochhammerInfinity (-c*q) q) (T 1)
    · exact hc
    · exact hK
    · exact hTlim
    · intro n; simp [ch6Continuants]
    · intro n; simp [ch6Continuants]
    · intro n; exact (ch6_continuant_invariant u d T hrec n).2
    · exact hsumcoef
  have hU : qPochInf (-b*q) q ≠ 0 := by
    unfold qPochInf
    apply qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    intro k
    apply finiteQPoch_ne_zero_of_factors
    intro j
    rw [qPochhammerFactor]
    have hpow : (1:ℂ) - (-b*q)*q^j = 1 + b*q^(j+1) := by ring
    rw [hpow]
    exact hb j
  have hT0ne : T 0 ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero hU hG
  have hden : T 0 / (qPochhammerInfinity (-c*q) q * (1+c)) ≠ 0 := by
    exact div_ne_zero hT0ne (mul_ne_zero hK h1c)
  have hlim := hB.div hA hden
  have hratio : (T 1 / (qPochhammerInfinity (-c*q) q * (1+c))) /
      (T 0 / (qPochhammerInfinity (-c*q) q * (1+c))) =
      ch6G (a*q) b (l*q) q / ch6G a b l q := by
    have hT1 : T 1 = qPochInf (-b*q) q * ch6G (a*q) b (l*q) q := by
      rw [hTsucc 0]
      dsimp [ch6P, c]
      simp
    have hT0' : T 0 = qPochInf (-b*q) q * ch6G a b l q := by
      rw [hT0]
      rfl
    rw [hT1, hT0']
    rw [div_div_div_cancel_right₀ (mul_ne_zero hK h1c)]
    exact mul_div_mul_left _ _ hU
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [if_true, one_mul]
  exact ⟨hA.eventually_ne hden, hlim⟩
