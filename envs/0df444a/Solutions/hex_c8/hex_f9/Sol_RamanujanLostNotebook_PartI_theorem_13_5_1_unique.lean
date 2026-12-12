-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_5_1_unique
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:25:23.347724+00:00
-- url     : https://prove2.me/submissions/36aacd5d-f363-4052-a234-c549f7bc547f

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Definitions.hex_bd.hex_f6.Def_RNotes_Upstream_RRThetaForms
import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_6_1_y1`

Title: Explicit recursive coefficient y1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

-- In weights zero and one the partition multiplicity tuple is unique.
private theorem c1361y1_part0 :
    ch13Partitions 0 = {fun _ : Fin 0 => (0 : Fin 1)} := by
  classical
  ext t
  constructor
  · intro ht
    apply Finset.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  · intro _
    rw [ch13Partitions]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Fin.sum_univ_zero _

private theorem c1361y1_part1 :
    ch13Partitions 1 = {fun _ : Fin 1 => (1 : Fin 2)} := by
  classical
  ext t
  constructor
  · intro ht
    rw [ch13Partitions] at ht
    have hv : (t 0).val = 1 := by
      simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul] using
        (Finset.mem_filter.mp ht).2
    apply Finset.mem_singleton.mpr
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simpa using hv
  · intro ht
    rw [Finset.mem_singleton] at ht
    subst t
    norm_num [ch13Partitions, Fin.sum_univ_one]

-- The j=1 summand is zero because the preceding coefficient vector is zero.
private theorem c1361y1_rec (z : ℂ) :
    ch13Rec z (fun _ => 0) 1 = -(ch13ThetaScaled 2 0 1 z) / (1-z) := by
  classical
  norm_num [ch13Rec, Finset.sum_range_succ, c1361y1_part0, c1361y1_part1,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.prod_univ_zero, Fin.prod_univ_one,
    qPoch, Finset.prod_range_succ, Nat.factorial] <;> ring

private theorem c1361y1_psi (z : ℂ) :
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  have ht := RNotesQseries.two_mul_triangular n
  have he : n * (n+1) / 2 = RNotesQseries.triangular n := by omega
  rw [he]

-- The integer exponent in theta_(1,1) is twice the forward triangular
-- exponent, even on the negative half-line.
theorem c1361y1_weighted (z : ℂ) (hz2 : ‖z^2‖ < 1) :
    ch13ThetaScaled 1 1 0 z = RNotes.eulerFunction (z^2)^3 := by
  rw [RNotes.JacobiWeightedCube.eulerFunction_cube_bilateral (z^2) hz2]
  unfold ch13ThetaScaled
  apply tsum_congr
  intro n
  have ht : (2 : ℤ) * (RNotes.thetaForwardExponent n : ℤ) = n * (n+1) := by
    rw [RNotes.thetaForwardExponent_cast, RNotes.thetaForwardInteger, mul_comm]
    exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
  have he : (n*n+1*n+(0:ℤ)).toNat = 2 * RNotes.thetaForwardExponent n := by
    have he' : n*n+1*n+(0:ℤ) = ((2 * RNotes.thetaForwardExponent n : ℕ) : ℤ) := by
      push_cast
      nlinarith only [ht]
    exact (congrArg Int.toNat he').trans (Int.toNat_natCast _)
  have hf : ch13Falling n 1 = (n:ℂ) := by
    simp [ch13Falling]
  change (-1:ℂ)^n * ch13Falling n 1 * z^(n*n+1*n+(0:ℤ)).toNat =
    RNotes.JacobiWeightedCube.weightedTerm (z^2) n
  rw [hf, he, pow_mul, RNotes.JacobiWeightedCube.weightedTerm, Int.cast_negOnePow]

-- The regularizing exponent makes the numerator exactly the negative
-- of f(-z,-z), by the bijective integer shift n ↦ n+1.
private theorem c1361y1_numerator (z : ℂ) (hz0 : z ≠ 0) :
    ch13ThetaScaled 2 0 1 z = -RNotes.ramanujanTheta (-z) (-z) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => n+1
      invFun := fun n => n-1
      left_inv := by
        intro n
        change (n + 1) - 1 = n
        omega
      right_inv := by
        intro n
        change (n - 1) + 1 = n
        omega }
  have hr : z^2 = (-z)*(-z) := by ring
  have hd : -z/z = (-1:ℂ) := by field_simp [hz0]
  unfold ch13ThetaScaled RNotes.ramanujanTheta
  calc
    _ = ∑' n : ℤ, -RNotes.ramanujanThetaTerm (-z) (-z) (e n) := by
      apply tsum_congr
      intro n
      have hterm := RNotes.thetaTerm_eq_jacobiTerm_of_sq
        (-z) (-z) z (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hr (e n)
      rw [hd] at hterm
      rw [hterm]
      change (-1:ℂ)^n * ch13Falling n 0 * z^(n*n+2*n+(1:ℤ)).toNat =
        -((-1:ℂ)^(n+1) * z^((n+1)^2 : ℤ))
      have he : (n*n+2*n+(1:ℤ)).toNat = ((n+1)^2 : ℤ).toNat := by
        congr 1
        ring
      have hp : z^((n+1)^2 : ℤ).toNat = z^((n+1)^2 : ℤ) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg (n+1))]
      rw [show ch13Falling n 0 = 1 by simp [ch13Falling], mul_one, he, hp,
        zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0) n 1, zpow_one]
      ring
    _ = _ := by
      rw [tsum_neg, e.tsum_eq]

private theorem c1361y1_main (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    thetaPsi z ≠ 0 ∧
    ch13Y z 1 = 1 / ((1-z) * thetaPsi z^2) := by
  have hz2 : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  let E : ℂ := RNotes.qPochhammerInfinity (z^2) (z^2)
  let O : ℂ := RNotes.qPochhammerInfinity z (z^2)
  have hE : E ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero (z^2) hz2
  have hO : O ≠ 0 := RNotes.PartII.Chapter04.Entry_4_2_7.oddProduct_ne_zero z hz
  have h1 : 1-z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    rw [h', norm_one] at hz
    exact (lt_irrefl (1:ℝ)) hz
  have hpsi : thetaPsi z = E/O := by
    rw [c1361y1_psi]
    exact (RNotes.PartII.Chapter04.Entry_4_2_7.specializedProductQuotient_eq_psi z hz).symm
  have htheta : RNotes.ramanujanTheta (-z) (-z) = O*O*E := by
    have hm : (-z)*(-z) = z^2 := by ring
    have hb : ‖(-z)*(-z)‖ < 1 := by rwa [hm]
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-z) (-z)
      (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hb]
    unfold RNotes.ramanujanThetaProduct
    rw [neg_neg, hm]
  constructor
  · rw [hpsi]
    exact div_ne_zero hE hO
  · have hy : ch13Y z 1 =
        ch13Rec z (fun _ => 0) 1 / ch13ThetaScaled 1 1 0 z := by
      simp [ch13Y, ch13YVec]
    rw [hy, c1361y1_rec, c1361y1_numerator z hz0, htheta,
      c1361y1_weighted z hz2, neg_neg, hpsi]
    change ((O*O*E)/(1-z))/E^3 = 1/((1-z)*(E/O)^2)
    field_simp [hE, hO, h1] <;> ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem RamanujanLostNotebook.PartI.entry_13_6_1_y1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    thetaPsi (q : ℂ) ≠ 0 ∧
    ch13Y (q : ℂ) 1 = 1 / ((1 - (q : ℂ)) * thetaPsi (q : ℂ) ^ 2) := by
  have hqC0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hq0)
  have hqC : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    linarith
  exact c1361y1_main (q : ℂ) hqC0 hqC

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_5_1_unique`

Title: Existence and uniqueness of the recursive coefficients.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.5.1, p. 291, eq. (13.5.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology

noncomputable section

-- The theta series `theta_(1,1)` is the cube of the Euler function, hence
-- nonzero on the open unit disk.
private lemma theta_one_one_ne (q : ℂ) (hq : ‖q‖ < 1) :
    ch13ThetaScaled 1 1 0 q ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [c1361y1_weighted q hq2]
  exact pow_ne_zero 3 (RNotes.Upstream.eulerFunction_ne_zero (q ^ 2) hq2)

-- The theta series `theta_(1,0)` vanishes: the map n ↦ -1-n is an involution
-- sending each term to its negative.
private lemma theta_one_zero_zero (q : ℂ) : ch13ThetaScaled 1 0 0 q = 0 := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => -1 - n
      invFun := fun n => -1 - n
      left_inv := by intro n; simp
      right_inv := by intro n; simp }
  have hterm : ∀ n : ℤ,
      (-1:ℂ)^(e n) * ch13Falling (e n) 0 * q^((e n * e n + 1 * e n + (0:ℤ)).toNat)
        = -((-1:ℂ)^n * ch13Falling n 0 * q^(n*n + 1*n + (0:ℤ)).toNat) := by
    intro n
    have he : e n = -1 - n := rfl
    have hfall : ch13Falling (-1 - n) 0 = 1 := by simp [ch13Falling]
    have hfall0 : ch13Falling n 0 = 1 := by simp [ch13Falling]
    have hexp : (((-1 : ℤ) - n) * ((-1 : ℤ) - n) + (1:ℤ) * ((-1 : ℤ) - n) + (0:ℤ))
        = (n*n + 1*n + (0:ℤ)) := by ring
    have hneg : (-1:ℂ)^((-1 : ℤ) - n) = -((-1:ℂ)^n) := by
      have h1 : (-1:ℂ)^((-1 : ℤ) - n) = (-1:ℂ)^(-1 : ℤ) * (-1:ℂ)^(-n) := by
        have h := zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0) (-1 : ℤ) (-n)
        rw [show (-1:ℤ) + (-n) = (-1 : ℤ) - n by ring] at h
        exact h
      have h2 : (-1:ℂ)^(-1 : ℤ) = -1 := by
        rw [show (-1:ℤ) = -(1:ℤ) by omega, zpow_neg, zpow_one]
        norm_num
      rw [h1, h2, zpow_neg]
      have hpm : (-1:ℂ)^n = 1 ∨ (-1:ℂ)^n = -1 := by
        rcases Int.even_or_odd n with h | h
        · left; exact h.neg_one_zpow
        · right; exact h.neg_one_zpow
      rcases hpm with h | h <;> rw [h] <;> ring
    rw [he, hfall, hfall0, hexp, hneg]
    ring
  have h : ch13ThetaScaled 1 0 0 q = -ch13ThetaScaled 1 0 0 q := by
    unfold ch13ThetaScaled
    have h1 : (∑' n : ℤ, (-1:ℂ)^n * ch13Falling n 0 * q^(n*n + 1*n + ((0:ℕ):ℤ)).toNat)
        = ∑' n : ℤ, (-1:ℂ)^(e n) * ch13Falling (e n) 0 * q^((e n * e n + 1 * e n + ((0:ℕ):ℤ)).toNat) := by
      exact (e.tsum_eq (fun n => (-1:ℂ)^n * ch13Falling n 0 * q^(n*n + 1*n + ((0:ℕ):ℤ)).toNat)).symm
    calc
      (∑' n : ℤ, (-1:ℂ)^n * ch13Falling n 0 * q^(n*n + 1*n + ((0:ℕ):ℤ)).toNat)
          = ∑' n : ℤ, (-1:ℂ)^(e n) * ch13Falling (e n) 0 * q^((e n * e n + 1 * e n + ((0:ℕ):ℤ)).toNat) := h1
      _ = ∑' n : ℤ, -((-1:ℂ)^n * ch13Falling n 0 * q^(n*n + 1*n + ((0:ℕ):ℤ)).toNat) := by
        apply tsum_congr
        intro n
        exact hterm n
      _ = -∑' n : ℤ, (-1:ℂ)^n * ch13Falling n 0 * q^(n*n + 1*n + ((0:ℕ):ℤ)).toNat := by
        rw [tsum_neg]
  linear_combination (1/2) * h

-- The N=0 recursion is just the theta series `theta_(1,0)`.
private lemma rec_zero (q : ℂ) (y : ℕ → ℂ) :
    ch13Rec q y 0 = ch13ThetaScaled 1 0 0 q := by
  classical
  simp [ch13Rec, ch13Partitions, qPoch]

-- Membership in `ch13Partitions j`.
private lemma mem_partitions {j : ℕ} (t : Fin j → Fin (j+1)) :
    t ∈ ch13Partitions j ↔ ∑ i : Fin j, (i.val+1)*(t i).val = j := by
  simp [ch13Partitions]

-- The unique partition of N with a nonzero top multiplicity.
private noncomputable def single (N : ℕ) (_hN : 1 ≤ N) : Fin N → Fin (N+1) :=
  fun i => if i.val = N - 1 then 1 else 0

private lemma fin_one_val (N : ℕ) (hN : 1 ≤ N) : (1 : Fin (N+1)).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma single_top (N : ℕ) (hN : 1 ≤ N) :
    single N hN ⟨N-1, by omega⟩ = 1 := by
  simp [single]

private lemma single_mem (N : ℕ) (hN : 1 ≤ N) : single N hN ∈ ch13Partitions N := by
  classical
  rw [mem_partitions]
  have hsum : (∑ i : Fin N, (i.val+1)*(single N hN i).val) = N := by
    have h := Finset.sum_eq_single (s := Finset.univ)
      (f := fun i : Fin N => (i.val+1)*(single N hN i).val) (⟨N-1, by omega⟩ : Fin N)
      (by
        intro b hb hne
        have hb' : b.val ≠ N-1 := by
          intro h
          apply hne
          exact Fin.ext h
        simp [single, hb'])
      (by intro h; exact (h (Finset.mem_univ _)).elim)
    rw [h, single_top N hN, fin_one_val N hN, Nat.sub_add_cancel hN, Nat.mul_one]
  exact hsum

private lemma single_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ i : Fin N, (single N hN i).val) = 1 := by
  classical
  have h := Finset.sum_eq_single (s := Finset.univ)
    (f := fun i : Fin N => (single N hN i).val) (⟨N-1, by omega⟩ : Fin N)
    (by
      intro b hb hne
      have hb' : b.val ≠ N-1 := by
        intro h
        apply hne
        exact Fin.ext h
      simp [single, hb'])
    (by intro h; exact (h (Finset.mem_univ _)).elim)
  rw [h, single_top N hN, fin_one_val N hN]

private lemma single_prod (N : ℕ) (hN : 1 ≤ N) (y : ℕ → ℂ) :
    (∏ i : Fin N, y (i.val+1) ^ (single N hN i).val) = y N := by
  classical
  have h := Finset.prod_eq_single (s := Finset.univ)
    (f := fun i : Fin N => y (i.val+1) ^ (single N hN i).val) (⟨N-1, by omega⟩ : Fin N)
    (by
      intro b hb hne
      have hb' : b.val ≠ N-1 := by
        intro h
        apply hne
        exact Fin.ext h
      simp [single, hb'])
    (by intro h; exact (h (Finset.mem_univ _)).elim)
  rw [h, single_top N hN, fin_one_val N hN, Nat.sub_add_cancel hN]
  simp

private lemma single_fact (N : ℕ) (hN : 1 ≤ N) :
    (∏ i : Fin N, ((Nat.factorial (single N hN i).val : ℕ) : ℂ)) = 1 := by
  classical
  have h := Finset.prod_eq_single (s := Finset.univ)
    (f := fun i : Fin N => ((Nat.factorial (single N hN i).val : ℕ) : ℂ)) (⟨N-1, by omega⟩ : Fin N)
    (by
      intro b hb hne
      have hb' : b.val ≠ N-1 := by
        intro h
        apply hne
        exact Fin.ext h
      simp [single, hb'])
    (by intro h; exact (h (Finset.mem_univ _)).elim)
  rw [h, single_top N hN, fin_one_val N hN]
  simp

-- If the top multiplicity is nonzero, the partition is `single`.
private lemma partition_top (N : ℕ) (hN : 1 ≤ N) (t : Fin N → Fin (N+1))
    (ht : t ∈ ch13Partitions N) (h : (t ⟨N-1, by omega⟩).val ≠ 0) :
    t = single N hN := by
  classical
  have hsum := (mem_partitions t).mp ht
  have htop_le : N * (t ⟨N-1, by omega⟩).val ≤ N := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (i.val+1)*(t i).val := by
      intro i hi; positivity
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin N => (i.val+1)*(t i).val) hnonneg (Finset.mem_univ (⟨N-1, by omega⟩ : Fin N))
    rw [hsum] at h
    simpa [Nat.sub_add_cancel hN] using h
  have htop_pos : 0 < (t ⟨N-1, by omega⟩).val := Nat.pos_of_ne_zero h
  have htop_eq : (t ⟨N-1, by omega⟩).val = 1 := by
    have hge : N ≤ N * (t ⟨N-1, by omega⟩).val := by
      have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt htop_pos)
      simpa using this
    have heq : N * (t ⟨N-1, by omega⟩).val = N * 1 := by
      rw [Nat.mul_one]
      exact le_antisymm htop_le hge
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (by omega : N ≠ 0)) heq
  have hrest : ∀ i : Fin N, i ≠ ⟨N-1, by omega⟩ → (t i).val = 0 := by
    intro i hi
    have hsum_erase : (∑ j ∈ Finset.univ.erase (⟨N-1, by omega⟩ : Fin N), (j.val+1)*(t j).val) = 0 := by
      have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin N)))
        (f := fun j => (j.val+1)*(t j).val) (a := (⟨N-1, by omega⟩ : Fin N))
        (Finset.mem_univ _)
      rw [hsum] at hsplit
      simp [htop_eq] at hsplit
      omega
    have hnonneg : ∀ j ∈ Finset.univ.erase (⟨N-1, by omega⟩ : Fin N), 0 ≤ (j.val+1)*(t j).val := by
      intro j hj; positivity
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_erase
    have hi' : i ∈ Finset.univ.erase (⟨N-1, by omega⟩ : Fin N) := by
      simp [hi]
    have hmul := hzero i hi'
    rcases Nat.mul_eq_zero.mp hmul with h1 | h2
    · omega
    · exact h2
  funext i
  by_cases hi : i = ⟨N-1, by omega⟩
  · subst hi
    rw [single_top N hN]
    apply Fin.ext
    rw [fin_one_val N hN]
    exact htop_eq
  · have hiv : i.val ≠ N-1 := by
      intro h
      apply hi
      exact Fin.ext h
    apply Fin.ext
    simp [single, hiv, hrest i hi]

-- `ch13Rec` only sees the coefficients `y 1, …, y N`.
private lemma rec_congr (q : ℂ) (y y' : ℕ → ℂ) (N : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ N → y i = y' i) :
    ch13Rec q y N = ch13Rec q y' N := by
  classical
  unfold ch13Rec
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro t ht
  have hjN : j ≤ N := by
    rw [Finset.mem_range] at hj
    omega
  have hprod : (∏ i : Fin j, y (i.val+1) ^ (t i).val) =
      (∏ i : Fin j, y' (i.val+1) ^ (t i).val) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi1 : 1 ≤ i.val + 1 := by omega
    have hin : i.val + 1 ≤ N := by
      have := i.isLt
      omega
    rw [h (i.val+1) hi1 hin]
  rw [hprod]

-- The recursion is affine in the newest coefficient `y N`, with slope `-Θ`.
private lemma rec_affine (q : ℂ) (y : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ch13Rec q y N = ch13Rec q (Function.update y N 0) N - y N * ch13ThetaScaled 1 1 0 q := by
  classical
  let term : ∀ j : ℕ, (ℕ → ℂ) → (Fin j → Fin (j+1)) → ℂ := fun j y t =>
    (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
    (∏ i : Fin j, y (i.val + 1) ^ (t i).val) *
    ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
      ((N - j) * (N - j + 1) / 2) q /
    (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))
  have hrec : ch13Rec q y N =
      ∑ j ∈ Finset.range (N+1), ∑ t ∈ ch13Partitions j, term j y t := by
    unfold ch13Rec
    rfl
  have hrec' : ch13Rec q (Function.update y N 0) N =
      ∑ j ∈ Finset.range (N+1), ∑ t ∈ ch13Partitions j, term j (Function.update y N 0) t := by
    unfold ch13Rec
    rfl
  rw [hrec, hrec', Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : (∑ j ∈ Finset.range N, ∑ t ∈ ch13Partitions j, term j y t)
      = (∑ j ∈ Finset.range N, ∑ t ∈ ch13Partitions j, term j (Function.update y N 0) t) := by
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro t ht
    have hjN : j < N := Finset.mem_range.mp hj
    have hprod : (∏ i : Fin j, y (i.val + 1) ^ (t i).val) =
        (∏ i : Fin j, Function.update y N 0 (i.val + 1) ^ (t i).val) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hiN : i.val + 1 ≠ N := by
        have := i.isLt
        omega
      simp only [Function.update_apply]
      simp [hiN]
    simp only [term]
    rw [hprod]
  rw [hlow]
  have htop : (∑ t ∈ ch13Partitions N, term N y t)
      = (∑ t ∈ ch13Partitions N, term N (Function.update y N 0) t) - y N * ch13ThetaScaled 1 1 0 q := by
    have hsplit_y := Finset.add_sum_erase (ch13Partitions N) (fun t => term N y t) (single_mem N hN)
    have hsplit_u := Finset.add_sum_erase (ch13Partitions N)
      (fun t => term N (Function.update y N 0) t) (single_mem N hN)
    have hrest : (∑ t ∈ (ch13Partitions N).erase (single N hN), term N y t)
        = (∑ t ∈ (ch13Partitions N).erase (single N hN), term N (Function.update y N 0) t) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htmem : t ∈ ch13Partitions N := Finset.mem_of_mem_erase ht
      have hne : t ≠ single N hN := Finset.ne_of_mem_erase ht
      have hzero : (t ⟨N-1, by omega⟩).val = 0 := by
        by_contra h
        exact hne (partition_top N hN t htmem h)
      have hprod : (∏ i : Fin N, y (i.val + 1) ^ (t i).val) =
          (∏ i : Fin N, Function.update y N 0 (i.val + 1) ^ (t i).val) := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hiN : i = ⟨N-1, by omega⟩
        · subst hiN
          rw [hzero]
          simp [Nat.sub_add_cancel hN]
        · have hiN' : i.val + 1 ≠ N := by
            intro h
            apply hiN
            apply Fin.ext
            simp only [Fin.val_mk]
            omega
          simp only [Function.update_apply]
          simp [hiN']
      simp only [term]
      rw [hprod]
    rw [← hsplit_y, ← hsplit_u, hrest]
    have hsingle_y : term N y (single N hN) = - y N * ch13ThetaScaled 1 1 0 q := by
      simp only [term]
      rw [single_sum N hN, single_prod N hN, single_fact N hN]
      simp [qPoch]
    have hsingle_u : term N (Function.update y N 0) (single N hN) = 0 := by
      simp only [term]
      rw [single_sum N hN, single_prod N hN (Function.update y N 0), single_fact N hN]
      simp [qPoch]
    rw [hsingle_y, hsingle_u]
    ring
  rw [htop]
  ring

-- Uncomputed entries of the triangular recursion are zero.
private lemma yvec_of_lt (q : ℂ) : ∀ M i, M < i → ch13YVec q M i = 0
  | 0, i, _ => by simp [ch13YVec]
  | M+1, i, h => by
      have hi : i ≠ M+1 := by omega
      simp [ch13YVec, hi, yvec_of_lt q M i (by omega)]

private lemma yvec_zero (q : ℂ) : ∀ M, ch13YVec q M 0 = 0
  | 0 => by simp [ch13YVec]
  | M+1 => by
      have h : (0 : ℕ) ≠ M+1 := by omega
      simp [ch13YVec, h, yvec_zero q M]

-- Once the recursion has reached index `i`, the entry stabilises.
private lemma yvec_eq_y (q : ℂ) : ∀ M i, 1 ≤ i → i ≤ M → ch13YVec q M i = ch13Y q i
  | 0, i, h1, h2 => by omega
  | M+1, i, h1, h2 => by
      by_cases hi : i = M+1
      · subst hi
        simp [ch13Y]
      · have h2' : i ≤ M := by omega
        simp [ch13YVec, hi, yvec_eq_y q M i h1 h2']

private lemma yvec_update (q : ℂ) (M : ℕ) :
    Function.update (ch13YVec q (M+1)) (M+1) 0 = ch13YVec q M := by
  funext i
  by_cases hi : i = M+1
  · subst hi
    rw [Function.update_self]
    rw [yvec_of_lt q M (M+1) (by omega)]
  · rw [Function.update_of_ne hi]
    simp [ch13YVec, hi]

private lemma yvec_top (q : ℂ) (M : ℕ) :
    ch13YVec q (M+1) (M+1) = ch13Rec q (ch13YVec q M) (M+1) / ch13ThetaScaled 1 1 0 q := by
  simp [ch13YVec]

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ N : ℕ, ch13Rec q (ch13Y q) N = 0) ∧
    (∀ y : ℕ → ℂ, y 0 = 0 → (∀ N : ℕ, ch13Rec q y N = 0) → y = ch13Y q) := by
  have hYrec : ∀ N : ℕ, ch13Rec q (ch13Y q) N = 0 := by
    intro N
    cases N with
    | zero =>
        rw [rec_zero, theta_one_zero_zero]
    | succ M =>
        have hcongr : ch13Rec q (ch13Y q) (M+1) = ch13Rec q (ch13YVec q (M+1)) (M+1) := by
          apply rec_congr
          intro i hi1 hi2
          exact (yvec_eq_y q (M+1) i hi1 hi2).symm
        rw [hcongr]
        rw [rec_affine q (ch13YVec q (M+1)) (M+1) (by omega)]
        rw [yvec_update q M]
        rw [yvec_top q M]
        rw [div_mul_cancel₀ _ (theta_one_one_ne q hq)]
        ring
  constructor
  · exact hYrec
  · intro y hy0 hyrec
    funext i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi0 : i = 0
      · subst hi0
        rw [hy0]
        simp [ch13Y, ch13YVec]
      · have hi1 : 1 ≤ i := by omega
        have hcongr : ch13Rec q (Function.update y i 0) i =
            ch13Rec q (Function.update (ch13Y q) i 0) i := by
          apply rec_congr
          intro j hj1 hj2
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hji, Function.update_of_ne hji]
            exact ih j (by omega)
        have hyi : ch13Rec q y i = 0 := hyrec i
        have hYi : ch13Rec q (ch13Y q) i = 0 := hYrec i
        rw [rec_affine q y i hi1] at hyi
        rw [rec_affine q (ch13Y q) i hi1] at hYi
        rw [← hcongr] at hYi
        have h1 : ch13Rec q (Function.update y i 0) i = y i * ch13ThetaScaled 1 1 0 q := by
          rw [sub_eq_zero] at hyi
          exact hyi
        have h2 : ch13Rec q (Function.update y i 0) i =
            ch13Y q i * ch13ThetaScaled 1 1 0 q := by
          rw [sub_eq_zero] at hYi
          exact hYi
        rw [h1] at h2
        exact mul_right_cancel₀ (theta_one_one_ne q hq) h2
