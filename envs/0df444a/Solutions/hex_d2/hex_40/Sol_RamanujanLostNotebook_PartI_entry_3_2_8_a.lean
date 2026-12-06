-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_8_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:21:01.910482+00:00
-- url     : https://prove2.me/submissions/b727c24c-a26b-403b-883e-82a8e1bd4924

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_83.hex_73.Def_RNotes_PartI_Chapter03_Entry_3_2_8
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_8_a`

Title: Reciprocal radical expression a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.8, p. 89, eq. (3.2.5).
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_8.entry_3_2_8`, first conjunct (with `Entry_3_2_8.u`; right side `(1 + √5)/2 + R (q ^ 5)`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `ch03RRReal q = Real.rpow q (1/5) * (ch03RRF q).re` versus rnote real `RNotes.PartI.Chapter02.R q` (`limUnder` of `rrApprox q`). Link: `RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_ofReal`, `RRConvergentBridge.rrApprox_tendsto_real_H_div_G`, or `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` with `RRThetaBridge.F_eq_rrUnitC`. Here at `q ^ 5`.
Difference: node uses `(eulerF (x : ℂ)).re` (complex product, real part); rnote uses real `RNotes.PartI.Chapter02.f (-x) = qPochR x x`. Cast via `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast`.
Difference: extra conjunct `1 + (√5 - 1)/2 * (√(u^2 + 1) - u)^(1/5) ≠ 0`, not in rnote; it follows from the identity itself because the right side is positive (`RNotes.PartI.Chapter03.RRThetaBridge.R_pos_from_product`).
Difference: extra conjuncts `ch03RRConverges (q ^ 5)` (stated twice), `f(-q)^6 ≠ 0`, `f(-q) ≠ 0`, three `Multipliable` facts.
Difference: the node writes `Real.rpow x (1 / 5)` where rnote writes `x ^ ((1 : ℝ) / 5)` (same function).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open RNotes.PartI.Chapter03 (F G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02 (R R_eq_of_tendsto qPochR qPochR_pos f_neg)

-- At depth n+1 the exceptional initial B component is absent.
private theorem entry328a_continuants (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n + 1) =
      ((K q 0 (n + 1), K q 0 (n + 2)),
       (K q 1 n, K q 1 (n + 1))) := by
  induction n with
  | zero =>
      norm_num [ch03Continuants, K]
  | succ n ih =>
      change
        (((ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.2,
          (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.2 +
            q ^ (n + 1 + 1) *
              (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.1),
         ((ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.2,
          (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.2 +
            q ^ (n + 1 + 1) *
              (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.1)) =
        ((K q 0 (n + 1 + 1), K q 0 (n + 1 + 2)),
         (K q 1 (n + 1), K q 1 (n + 2)))
      simp only [ih, K_step q 0 (n + 1), K_step q 1 n, Nat.zero_add,
        show 1 + n + 1 = n + 1 + 1 by omega]

private theorem entry328a_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      K q 1 n / K q 0 (n + 1) := by
  cases n with
  | zero =>
      simp [ch03Convergent, ch03Continuants, K]
  | succ n =>
      unfold ch03Convergent
      rw [entry328a_continuants q n]

private theorem entry328a_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (nhds (H q / G q)) := by
  have hf : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => K q 1 n / K q 0 (n + 1)) := by
    funext n
    exact entry328a_convergent q n
  rw [hf]
  simpa only [K_eq_rrPolyH, K_eq_rrPoly] using schur_quotient_tendsto q hq

private theorem entry328a_RRF_eq (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRF q = F q := by
  classical
  rw [F_eq_H_div_G q hq]
  unfold ch03RRF ch03SequenceValue
  have he : ∃ z : ℂ, Tendsto (ch03Convergent (fun k : ℕ => q ^ k))
      atTop (nhds z) := ⟨H q / G q, entry328a_tendsto q hq⟩
  rw [dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) (entry328a_tendsto q hq)

private theorem entry328a_converges (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q := by
  unfold ch03RRConverges
  rw [entry328a_RRF_eq q hq, F_eq_H_div_G q hq]
  exact entry328a_tendsto q hq

private theorem entry328a_real_eq (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ch03RRReal q = R q := by
  have hc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  unfold ch03RRReal
  rw [entry328a_RRF_eq (q : ℂ) hc, F_eq_H_div_G (q : ℂ) hc]
  exact (R_eq_of_tendsto (rrApprox_tendsto_real_H_div_G q hq hq1)).symm

private theorem entry328a_euler_re (x : ℝ) (hx : |x| < 1) :
    (eulerF (x : ℂ)).re = qPochR x x := by
  have hc : (qPochR x x : ℂ) = eulerF (x : ℂ) :=
    RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x x hx
  simpa only [Complex.ofReal_re] using (congrArg Complex.re hc).symm

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open RNotes.PartI.Chapter03 (F G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02 (R R_eq_of_tendsto qPochR qPochR_pos f_neg)
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
  let u : ℝ := (11 + 125 * q * (eulerF ((q : ℂ) ^ 5)).re ^ 6 / (eulerF (q : ℂ)).re ^ 6) / 2
  let v : ℝ := (1 + 5 * q * (eulerF ((q : ℂ) ^ 25)).re / (eulerF (q : ℂ)).re) / 2
  (ch03RRConverges ((q : ℂ) ^ 5)) ∧
  ((((eulerF (q : ℂ))).re ^ 6) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 5) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k)) ∧
  (((eulerF (q : ℂ))).re ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 25) * ((q : ℂ) ^ 25) ^ k)) ∧
  ((1 + ((((Real.sqrt 5) - 1) / 2) * ((Real.rpow ((Real.sqrt ((u ^ 2) + 1)) - u)) ((1 / 5) : ℝ)))) ≠ 0) ∧
  (ch03RRConverges ((q ^ 5) : ℂ)) ∧
  (Real.sqrt 5 / (1 + (Real.sqrt 5 - 1) / 2 * Real.rpow (Real.sqrt (u ^ 2 + 1) - u) (1 / 5 : ℝ)) = (1 + Real.sqrt 5) / 2 + ch03RRReal (q ^ 5)) := by
  dsimp only
  have hq5pos : 0 < q ^ 5 := pow_pos hq 5
  have hq5lt : q ^ 5 < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  have hqa : |q| < 1 := by
    simpa only [abs_of_pos hq] using hq1
  have h5a : |q ^ 5| < 1 := by
    simpa only [abs_of_pos hq5pos] using hq5lt
  have hc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have h5c : ‖(q : ℂ) ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hc (by decide)
  have h25c : ‖(q : ℂ) ^ 25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hc (by decide)
  have hconv := entry328a_converges ((q : ℂ) ^ 5) h5c
  have hconv' : ch03RRConverges ((q ^ 5 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using hconv
  have heq : (eulerF (q : ℂ)).re = qPochR q q :=
    entry328a_euler_re q hqa
  have he5 : (eulerF ((q : ℂ) ^ 5)).re = qPochR (q ^ 5) (q ^ 5) := by
    simpa only [Complex.ofReal_pow] using entry328a_euler_re (q ^ 5) h5a
  have hE : (eulerF (q : ℂ)).re ≠ 0 := by
    rw [heq]
    exact (qPochR_pos _ _ hqa hqa).ne'
  have hm : Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k) :=
    (RNotes.qPochhammer_converges (q : ℂ) (q : ℂ) hc).multipliable
  have hm5 : Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 5) * ((q : ℂ) ^ 5) ^ k) :=
    (RNotes.qPochhammer_converges ((q : ℂ) ^ 5) ((q : ℂ) ^ 5) h5c).multipliable
  have hm25 : Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 25) * ((q : ℂ) ^ 25) ^ k) :=
    (RNotes.qPochhammer_converges ((q : ℂ) ^ 25) ((q : ℂ) ^ 25) h25c).multipliable
  let U : ℝ :=
    (11 + 125 * q * (eulerF ((q : ℂ) ^ 5)).re ^ 6 / (eulerF (q : ℂ)).re ^ 6) / 2
  have hu : U = RNotes.PartI.Chapter03.Entry_3_2_8.u q := by
    dsimp only [U]
    rw [he5, heq]
    simp only [RNotes.PartI.Chapter03.Entry_3_2_8.u, f_neg]
  have hR5 : ch03RRReal (q ^ 5) = R (q ^ 5) :=
    entry328a_real_eq (q ^ 5) hq5pos hq5lt
  have hidentity :
      Real.sqrt 5 / (1 + (Real.sqrt 5 - 1) / 2 *
        Real.rpow (Real.sqrt (U ^ 2 + 1) - U) (1 / 5 : ℝ)) =
        (1 + Real.sqrt 5) / 2 + ch03RRReal (q ^ 5) := by
    rw [hu, hR5]
    exact (RNotes.PartI.Chapter03.Entry_3_2_8.entry_3_2_8 q hq hq1).1
  have hRpos : 0 < R (q ^ 5) :=
    RNotes.PartI.Chapter03.RRThetaBridge.R_pos_from_product (q ^ 5) hq5pos hq5lt
  have hden : 1 + (Real.sqrt 5 - 1) / 2 *
      Real.rpow (Real.sqrt (U ^ 2 + 1) - U) (1 / 5 : ℝ) ≠ 0 := by
    intro hz
    have hbad := hidentity
    rw [hz, div_zero, hR5] at hbad
    have hs : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
    linarith only [hbad, hs, hRpos]
  exact ⟨hconv, pow_ne_zero 6 hE, hm5, hm, hE, hm25, hden, hconv, hidentity⟩
