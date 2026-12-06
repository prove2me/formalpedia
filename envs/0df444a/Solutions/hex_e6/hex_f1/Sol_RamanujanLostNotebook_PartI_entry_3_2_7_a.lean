-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_7_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:20:12.924709+00:00
-- url     : https://prove2.me/submissions/b2a83c74-1083-42a9-b5bf-bb8e8d1344af

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_9e.hex_65.Def_RNotes_PartI_Chapter03_Entry_3_2_7
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_7_a`

Title: Radical extraction of the Rogers fraction a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.7, p. 89.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_7.entry_3_2_7`, first conjunct (`(√(u q ^ 2 + 1) - u q) ^ (1/5) = R q`, with `Entry_3_2_7.u`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `ch03RRReal q = Real.rpow q (1/5) * (ch03RRF q).re` versus rnote real `RNotes.PartI.Chapter02.R q` (`limUnder` of `rrApprox q`). Link: `RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_ofReal`, `RRConvergentBridge.rrApprox_tendsto_real_H_div_G`, or `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` with `RRThetaBridge.F_eq_rrUnitC`.
Difference: node uses `(eulerF (x : ℂ)).re` (complex product, real part); rnote uses real `RNotes.PartI.Chapter02.f (-x) = qPochR x x`. Cast via `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast`.
Difference: extra conjuncts `ch03RRConverges q`, `q * f(-q^5)^6 ≠ 0`, `q^(1/5) * f(-q^5) ≠ 0` and four `Multipliable` facts; the node's `v` is defined but unused in this part.
Difference: the node writes `Real.rpow x (1 / 5)` where rnote writes `x ^ ((1 : ℝ) / 5)` (same function).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open RNotes.PartI.Chapter03 (F G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02 (R R_eq_of_tendsto qPochR qPochR_pos f_neg)

-- At depth n+1 the exceptional initial B component is absent.
private theorem entry327a_continuants (q : ℂ) (n : ℕ) :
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

private theorem entry327a_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      K q 1 n / K q 0 (n + 1) := by
  cases n with
  | zero =>
      simp [ch03Convergent, ch03Continuants, K]
  | succ n =>
      unfold ch03Convergent
      rw [entry327a_continuants q n]

private theorem entry327a_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (nhds (H q / G q)) := by
  have hf : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => K q 1 n / K q 0 (n + 1)) := by
    funext n
    exact entry327a_convergent q n
  rw [hf]
  simpa only [K_eq_rrPolyH, K_eq_rrPoly] using schur_quotient_tendsto q hq

private theorem entry327a_RRF_eq (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRF q = F q := by
  classical
  rw [F_eq_H_div_G q hq]
  unfold ch03RRF ch03SequenceValue
  have he : ∃ z : ℂ, Tendsto (ch03Convergent (fun k : ℕ => q ^ k))
      atTop (nhds z) := ⟨H q / G q, entry327a_tendsto q hq⟩
  rw [dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) (entry327a_tendsto q hq)

private theorem entry327a_converges (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q := by
  unfold ch03RRConverges
  rw [entry327a_RRF_eq q hq, F_eq_H_div_G q hq]
  exact entry327a_tendsto q hq

private theorem entry327a_real_eq (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ch03RRReal q = R q := by
  have hc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  unfold ch03RRReal
  rw [entry327a_RRF_eq (q : ℂ) hc, F_eq_H_div_G (q : ℂ) hc]
  exact (R_eq_of_tendsto (rrApprox_tendsto_real_H_div_G q hq hq1)).symm

private theorem entry327a_euler_re (x : ℝ) (hx : |x| < 1) :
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
  let u : ℝ := (11 + (eulerF (q : ℂ)).re ^ 6 / (q * (eulerF ((q : ℂ) ^ 5)).re ^ 6)) / 2
  let v : ℝ := (1 + (eulerF ((Real.rpow q (1 / 5 : ℝ)) : ℂ)).re / (Real.rpow q (1 / 5 : ℝ) * (eulerF ((q : ℂ) ^ 5)).re)) / 2
  (ch03RRConverges (q : ℂ)) ∧
  ((q * (((eulerF ((q : ℂ) ^ 5))).re ^ 6)) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 5) * ((q : ℂ) ^ 5) ^ k)) ∧
  ((((Real.rpow q) ((1 / 5) : ℝ)) * ((eulerF ((q : ℂ) ^ 5))).re) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (((Real.rpow q) ((1 / 5) : ℝ)) : ℂ) * (((Real.rpow q) ((1 / 5) : ℝ)) : ℂ) ^ k)) ∧
  (Real.rpow (Real.sqrt (u ^ 2 + 1) - u) (1 / 5 : ℝ) = ch03RRReal q) := by
  dsimp only
  let r : ℝ := Real.rpow q (1 / 5 : ℝ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq _
  have hr1 : r < 1 := Real.rpow_lt_one hq.le hq1 (by norm_num)
  have hc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have h5c : ‖(q : ℂ) ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hc (by decide)
  have hrc : ‖(r : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hqa : |q| < 1 := by
    simpa only [abs_of_pos hq] using hq1
  have h5 : |q ^ 5| < 1 := by
    rw [abs_pow, abs_of_pos hq]
    exact pow_lt_one₀ hq.le hq1 (by decide)
  have heq : (eulerF (q : ℂ)).re = qPochR q q :=
    entry327a_euler_re q hqa
  have he5 : (eulerF ((q : ℂ) ^ 5)).re = qPochR (q ^ 5) (q ^ 5) := by
    simpa only [Complex.ofReal_pow] using entry327a_euler_re (q ^ 5) h5
  have hE5 : qPochR (q ^ 5) (q ^ 5) ≠ 0 :=
    (qPochR_pos _ _ h5 h5).ne'
  have hd1 : q * (eulerF ((q : ℂ) ^ 5)).re ^ 6 ≠ 0 := by
    rw [he5]
    exact mul_ne_zero hq.ne' (pow_ne_zero 6 hE5)
  have hd2 : r * (eulerF ((q : ℂ) ^ 5)).re ≠ 0 := by
    rw [he5]
    exact mul_ne_zero hr0.ne' hE5
  have hm : Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k) :=
    (RNotes.qPochhammer_converges (q : ℂ) (q : ℂ) hc).multipliable
  have hm5 : Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 5) * ((q : ℂ) ^ 5) ^ k) :=
    (RNotes.qPochhammer_converges ((q : ℂ) ^ 5) ((q : ℂ) ^ 5) h5c).multipliable
  have hmr : Multipliable (fun k : ℕ => 1 - (r : ℂ) * (r : ℂ) ^ k) :=
    (RNotes.qPochhammer_converges (r : ℂ) (r : ℂ) hrc).multipliable
  refine ⟨entry327a_converges (q : ℂ) hc, hd1, hm, hm5, hd2, hmr, ?_⟩
  rw [entry327a_real_eq q hq hq1, heq, he5]
  simpa only [RNotes.PartI.Chapter03.Entry_3_2_7.u, f_neg, Real.rpow_eq_pow] using
    (RNotes.PartI.Chapter03.Entry_3_2_7.entry_3_2_7 q hq hq1).1
