-- Prove2me | solution 1 for DualChowExtensions.coloop_paving_sw_monotonicity_all_j
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:12:01.104948+00:00
-- url     : https://prove2.me/submissions/8899e4fb-aeee-4e88-9331-ae825ef9c8dc

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_84.hex_51.Thm_DualChowExtensions_coloop_paving_sw_base_identity
import Theorems.hex_af.hex_39.Thm_DualChowExtensions_coloop_paving_sw_term_identity
import Theorems.hex_2f.hex_02.Thm_DualChowExtensions_sumPrefix_linear_comb
import Theorems.hex_10.hex_c9.Thm_DualChowExtensions_sumPrefix_mul_left
import Theorems.hex_9d.hex_c7.Thm_DualChowExtensions_sumPrefix_nonneg

open DualChowExtensions

theorem solution
    (Φ φ : Nat → Int) (j : Nat)
    (hΦj_pos : 0 < Φ j)
    (hΦjp_nn : 0 ≤ Φ (j + 1))
    (hdec : Φ (j + 1) ≤ Φ j)
    (hge : ∀ k, k ≤ j → 0 ≤ φ k ∧ φ k ≤ Φ k)
    (hmono_k : ∀ k, k < j → Φ k * φ j ≤ φ k * Φ j)
    (hmono_j : Φ j * φ (j + 1) ≤ φ j * Φ (j + 1)) :
    let Pj := sumPrefix φ j
    let Sj := sumPrefix (fun k => Φ k - φ k) j
    let wj := Φ j + Pj
    let wjp := Φ (j + 1) + (Pj + φ j)
    let sj := Sj + (Φ j - φ j)
    let sjp := sj + (Φ (j + 1) - φ (j + 1))
    sj * wjp ≤ sjp * wj := by
  intro Pj Sj wj wjp sj sjp
  have hdiff :
      sjp * wj - sj * wjp
      = ((Φ (j + 1) - φ (j + 1)) * Φ j + (Φ j - φ j) * (Φ j - φ j - Φ (j + 1)))
        + ((Φ (j + 1) - φ (j + 1)) * Pj + (Φ j - φ j - Φ (j + 1)) * Sj) := by
    have e1 : sjp * wj - sj * wjp
            = (Φ (j + 1) - φ (j + 1)) * wj + sj * (Φ j - φ j - Φ (j + 1)) := by
      have hw : wjp = wj - (Φ j - φ j - Φ (j + 1)) := by
        dsimp only [wj, wjp]; omega
      have hs : sjp = sj + (Φ (j + 1) - φ (j + 1)) := rfl
      rw [hs, hw, Int.add_mul, Int.mul_sub]
      omega
    rw [e1]
    have e2 : (Φ (j + 1) - φ (j + 1)) * wj
            = (Φ (j + 1) - φ (j + 1)) * Φ j + (Φ (j + 1) - φ (j + 1)) * Pj := by
      dsimp only [wj]; exact Int.mul_add _ _ _
    have e3 : sj * (Φ j - φ j - Φ (j + 1))
            = (Φ j - φ j) * (Φ j - φ j - Φ (j + 1)) + (Φ j - φ j - Φ (j + 1)) * Sj := by
      dsimp only [sj]
      rw [Int.add_mul, Int.mul_comm Sj]
      omega
    rw [e2, e3]
    omega
  have hbase : 0 ≤ (Φ (j + 1) - φ (j + 1)) * Φ j + (Φ j - φ j) * (Φ j - φ j - Φ (j + 1)) := by
    rw [coloop_paving_sw_base_identity]
    have hsq : 0 ≤ (Φ j - φ j) * (Φ j - φ j) := by
      have hge_j := (hge j (Nat.le_refl j)).2
      exact Int.mul_nonneg (by omega) (by omega)
    omega
  have hpref_mul :
      0 ≤ Φ j * ((Φ (j + 1) - φ (j + 1)) * Pj + (Φ j - φ j - Φ (j + 1)) * Sj) := by
    dsimp only [Pj, Sj]
    rw [sumPrefix_linear_comb (Φ (j + 1) - φ (j + 1)) (Φ j - φ j - Φ (j + 1))
          φ (fun k => Φ k - φ k) j]
    rw [sumPrefix_mul_left]
    apply sumPrefix_nonneg
    intro k hk
    have hcomm :
        Φ j * ((Φ (j + 1) - φ (j + 1)) * φ k + (Φ j - φ j - Φ (j + 1)) * (Φ k - φ k))
        = Φ j * ((Φ k - φ k) * (Φ j - φ j - Φ (j + 1)) + φ k * (Φ (j + 1) - φ (j + 1))) := by
      rw [Int.mul_comm (Φ (j + 1) - φ (j + 1)) (φ k),
          Int.mul_comm (Φ j - φ j - Φ (j + 1)) (Φ k - φ k),
          Int.add_comm]
    rw [hcomm, coloop_paving_sw_term_identity]
    have hk_le : k ≤ j := Nat.le_of_lt hk
    have hge_k := hge k hk_le
    have hge_j := hge j (Nat.le_refl j)
    have ht1 : 0 ≤ (Φ k - φ k) * (Φ j - φ j) * (Φ j - Φ (j + 1)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have ht2 : 0 ≤ Φ (j + 1) * (φ k * Φ j - Φ k * φ j) :=
      Int.mul_nonneg hΦjp_nn (by have := hmono_k k hk; omega)
    have ht3 : 0 ≤ φ k * (φ j * Φ (j + 1) - Φ j * φ (j + 1)) :=
      Int.mul_nonneg hge_k.1 (by omega)
    omega
  have hprod : 0 ≤ Φ j * (sjp * wj - sj * wjp) := by
    rw [hdiff, Int.mul_add]
    have hb_mul : 0 ≤ Φ j * ((Φ (j + 1) - φ (j + 1)) * Φ j + (Φ j - φ j) * (Φ j - φ j - Φ (j + 1))) :=
      Int.mul_nonneg (by omega) hbase
    omega
  have hge0 : 0 ≤ sjp * wj - sj * wjp := by
    match h : sjp * wj - sj * wjp with
    | Int.ofNat m => exact Int.natCast_nonneg m
    | Int.negSucc m =>
      exfalso
      have hneg : sjp * wj - sj * wjp < 0 := by rw [h]; omega
      have hmul_neg : Φ j * (sjp * wj - sj * wjp) < 0 := by
        have hpos_neg : 0 < Φ j * (-(sjp * wj - sj * wjp)) :=
          Int.mul_pos hΦj_pos (by omega)
        rw [Int.mul_neg] at hpos_neg
        omega
      omega
  omega
