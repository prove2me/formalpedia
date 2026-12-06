-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:23:19.445387+00:00
-- url     : https://prove2.me/submissions/410dedc2-7dfb-4317-a3ac-178591c6d70c

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_45.hex_09.Def_RNotes_PartI_Chapter12_Entry_12_4_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_4_1`

Title: Bailey transformation for bilateral odd-pole sums.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.1, p. 273, eq. (12.4.2).
Follows from: `RNotes.PartI.Chapter12.Entry_12_4_1.entry_12_4_1 (q a) : RNotes.PartI.Chapter12.entry_12_4_1 q a`, display (12.4.2), statement def `RNotes.PartI.Chapter12.entry_12_4_1` in `RNotes/PartI/Chapter12/Statements.lean` (hypotheses `domain q ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ n : ℤ, a * q ^ (2 * n + 1) ≠ 1`).
Difference: the rnote hypotheses are the node's `hq`, `hq0`, `ha`, `hd0`; `hd1`, `hd2` are extra.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote writes `(1 / phi (-q)) * ∑' ... = (1 / theta (-(a * q)) (-(q / a))) * ∑' ...`; the node writes `(∑' ...) / thetaPhi (-q) = (∑' ...) / ramanujanTheta ((-a) * q) ((-q) / a)`.
Difference: statement-layer `RNotes.PartI.Chapter12.phi` sums `q ^ (n ^ 2)` with an integer exponent (zpow); platform `thetaPhi` uses `n.natAbs ^ 2`; termwise equal. `RNotes.PartI.Chapter12.psi` has the same formula as `thetaPsi`.
Difference: statement-layer `RNotes.PartI.Chapter12.theta` uses integer exponents (zpow); platform `ramanujanTheta` uses `Int.toNat` of the same nonnegative exponents; termwise equal.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

private theorem entry1241_mul_of_tendsto (f g : ℕ → ℂ) (L : ℂ)
    (hf : Summable f) (hg : Tendsto g atTop (𝓝 L)) :
    Summable (fun n => f n * g n) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hg).exists_norm_le
  have hs : Summable (fun n : ℕ => C * ‖f n‖) :=
    ((summable_norm_iff (E := ℂ)).mpr hf).mul_left C
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ ⟨n, rfl⟩) (norm_nonneg _)

private theorem entry1241_div_summable (b Q : ℂ)
    (hb : b ≠ 0) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (f : ℤ → ℂ) (hf : Summable f) :
    Summable (fun n : ℤ => f n / (1 - b * Q ^ n)) := by
  have hpow : Tendsto (fun n : ℕ => Q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hpos : Tendsto (fun n : ℕ => (1 - b * Q ^ n)⁻¹)
      atTop (𝓝 (1 : ℂ)) := by
    have ht : Tendsto (fun n : ℕ => 1 - b * Q ^ n) atTop
        (𝓝 (1 - b * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
    simpa using ht.inv₀ (by simp : 1 - b * 0 ≠ 0)
  have hneg : Tendsto (fun n : ℕ => Q ^ n / (Q ^ n - b))
      atTop (𝓝 (0 : ℂ)) := by
    have ht : Tendsto (fun n : ℕ => Q ^ n - b) atTop
        (𝓝 (0 - b)) := hpow.sub tendsto_const_nhds
    have hdiv := hpow.div ht (by simpa using hb : (0 : ℂ) - b ≠ 0)
    have hfun : ((fun n : ℕ => Q ^ n) / (fun n : ℕ => Q ^ n - b)) =
        (fun n : ℕ => Q ^ n / (Q ^ n - b)) := rfl
    rw [hfun, zero_div] at hdiv
    exact hdiv
  rw [summable_int_iff_summable_nat_and_neg] at hf ⊢
  constructor
  · simpa only [div_eq_mul_inv, zpow_natCast] using
      entry1241_mul_of_tendsto (fun n : ℕ => f (n : ℤ))
        (fun n : ℕ => (1 - b * Q ^ n)⁻¹) 1 hf.1 hpos
  · have hs := entry1241_mul_of_tendsto (fun n : ℕ => f (-(n : ℤ)))
        (fun n : ℕ => Q ^ n / (Q ^ n - b)) 0 hf.2 hneg
    refine hs.congr ?_
    intro n
    change f (-(n : ℤ)) * (Q ^ n / (Q ^ n - b)) =
      f (-(n : ℤ)) / (1 - b * Q ^ (-(n : ℤ)))
    have he : 1 - b * (Q ^ n)⁻¹ = (Q ^ n - b) / Q ^ n := by
      field_simp [pow_ne_zero n hQ0] <;> ring
    rw [zpow_neg, zpow_natCast, he, div_eq_mul_inv (f (-(n : ℤ))), inv_div]

private theorem entry1241_odd (q a : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    a * q ^ (2 * n + 1) = (a * q) * (q ^ 2) ^ n := by
  have he : (q ^ (2 : ℕ)) ^ n = q ^ ((2 : ℤ) * n) := by
    rw [← zpow_natCast q 2, ← zpow_mul] <;> norm_num
  rw [he, zpow_add₀ hq0, zpow_one]
  ring

private theorem entry1241_numerator (q w : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * w ^ n * q ^ ((n + 1) ^ 2)) := by
  have hs := RNotesQseries.PartI.Ch02.summable_jacobiInfiniteSeries_terms
    q ((-1 : ℂ) * w * q ^ 2) hq
  refine (hs.mul_left q).congr ?_
  intro n
  change q * (((-1 : ℂ) * w * q ^ 2) ^ n * q ^ (n ^ 2)) = _
  have he : (q ^ (2 : ℕ)) ^ n = q ^ ((2 : ℤ) * n) := by
    rw [← zpow_natCast q 2, ← zpow_mul] <;> norm_num
  have hshift : q ^ ((n + 1) ^ 2) = q ^ (2 * n) * q ^ (n ^ 2) * q := by
    calc
      _ = q ^ (2 * n + n ^ 2 + 1) := by congr 1 <;> ring
      _ = _ := by rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  rw [mul_zpow, mul_zpow, he, hshift]
  ring

private theorem entry1241_phi (q : ℂ) :
    RNotes.PartI.Chapter12.phi q = thetaPhi q := by
  unfold RNotes.PartI.Chapter12.phi thetaPhi
  apply tsum_congr
  intro n
  have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq n with h | h
    · exact congrArg (fun x : ℤ => x ^ 2) h
    · calc
        n ^ 2 = (-((n.natAbs : ℤ))) ^ 2 :=
          congrArg (fun x : ℤ => x ^ 2) h
        _ = _ := neg_sq _
  rw [he, zpow_natCast]

private theorem entry1241_theta (x y : ℂ) :
    RNotes.PartI.Chapter12.theta x y = ramanujanTheta x y := by
  unfold RNotes.PartI.Chapter12.theta ramanujanTheta
  apply tsum_congr
  intro n
  change x ^ RNotes.thetaForwardInteger n * y ^ RNotes.thetaBackwardInteger n =
    x ^ RNotes.thetaForwardExponent n * y ^ RNotes.thetaBackwardExponent n
  rw [← RNotes.thetaForwardExponent_cast n, ← RNotes.thetaBackwardExponent_cast n,
    zpow_natCast, zpow_natCast]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℤ, (1 - (a * (q ^ ((2 * n) + 1)))) ≠ 0)
    (hd1 : ∀ n : ℤ, (1 - (q ^ ((2 * n) + 1))) ≠ 0)
    (hd2 : ((thetaPhi ((-q))) * (ramanujanTheta (((-a) * q)) (((-q) / a)))) ≠ 0) :
    let s0 : ℤ → ℂ := fun n => ((((-1 : ℂ) ^ n) * (q ^ ((n + 1) ^ 2))) / (1 - (a * (q ^ ((2 * n) + 1)))))
    let s1 : ℤ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ ((n + 1) ^ 2))) / (1 - (q ^ ((2 * n) + 1))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℤ, s0 n) / (thetaPhi ((-q)))) = ((∑' n : ℤ, s1 n) / (ramanujanTheta (((-a) * q)) (((-q) / a)))) := by
  intro s0 s1
  clear hd1 hd2
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hs0 : Summable s0 := by
    have hs := entry1241_div_summable (a * q) (q ^ 2)
      (mul_ne_zero ha hq0) hQ0 hQ _
      (entry1241_numerator q 1 hq hq0)
    simp only [← entry1241_odd q a hq0, one_zpow, mul_one] at hs
    exact hs
  have hs1 : Summable s1 := by
    have hs := entry1241_div_summable ((1 : ℂ) * q) (q ^ 2)
      (mul_ne_zero one_ne_zero hq0) hQ0 hQ _
      (entry1241_numerator q a hq hq0)
    simp only [← entry1241_odd q 1 hq0] at hs
    simpa only [s1, one_mul] using hs
  refine ⟨hs0, hs1, ?_⟩
  have hp : ∀ n : ℤ, a * q ^ (2 * n + 1) ≠ 1 := by
    intro n he
    exact hd0 n (by rw [he, sub_self])
  have H := RNotes.PartI.Chapter12.Entry_12_4_1.entry_12_4_1 q a
  unfold RNotes.PartI.Chapter12.entry_12_4_1 at H
  have h := H ⟨hq, hq0, ha, hp⟩
  have hm (x y : ℂ) : 1 / y * x = x / y := by ring
  simpa only [s0, s1, entry1241_phi, entry1241_theta, neg_mul, neg_div, hm] using h
