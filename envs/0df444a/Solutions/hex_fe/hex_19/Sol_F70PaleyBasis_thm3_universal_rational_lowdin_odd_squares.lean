-- Prove2me | solution 1 for F70PaleyBasis.thm3_universal_rational_lowdin_odd_squares
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:31:36.888618+00:00
-- url     : https://prove2.me/submissions/519297a2-ca9f-4e60-a8d3-8b0e547eb56e

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV
import Theorems.hex_ec.hex_f6.Thm_F70PaleyBasis_mul_comm_3

open F70PaleyBasis

theorem solution (r : Int) :
    let L : Int := r * r * (r + 1) * (r * r + 1)
    let ev_q : Int := r * (r + 1) * (r * r + 1)
    let ev_1 : Int := r * (r + 1) * (r * r + 1) + r * (r * r + 1) * (r * r - 1)
    let ev_q2 : Int := r * (r + 1) * (r * r + 1) + r * (r * r + 1) * (r * r - 1) - (r + 1) * (r * r * r * r - 1)
    (r * r) * (ev_q * ev_q) = L * L ∧
    1 * (ev_1 * ev_1) = L * L ∧
    (r * r * r * r) * (ev_q2 * ev_q2) = L * L := by
  intro L ev_q ev_1 ev_q2
  have hsqmul : ∀ X Y : Int, (X * X) * (Y * Y) = (X * Y) * (X * Y) := by
    intro X Y
    calc (X * X) * (Y * Y)
        = X * (X * (Y * Y)) := Int.mul_assoc X X (Y * Y)
      _ = X * (X * Y * Y) := by rw [← Int.mul_assoc X Y Y]
      _ = X * (Y * X * Y) := by rw [Int.mul_comm X Y]
      _ = X * (Y * (X * Y)) := by rw [Int.mul_assoc Y X Y]
      _ = (X * Y) * (X * Y) := (Int.mul_assoc X Y (X * Y)).symm
  have hq : (r * r) * (ev_q * ev_q) = L * L := by
    have hL : L = r * ev_q := by
      simp only [L, ev_q, Int.mul_assoc]
    rw [hL]
    exact hsqmul r ev_q
  have h1_eq : ev_1 = L := by
    simp only [ev_1, L]
    have hcomm : r * (r + 1) * (r * r + 1) = r * (r * r + 1) * (r + 1) := mul_comm_3 r (r + 1) (r * r + 1)
    have hf : r * (r + 1) * (r * r + 1) + r * (r * r + 1) * (r * r - 1)
            = r * (r * r + 1) * ((r + 1) + (r * r - 1)) := by
      rw [hcomm, ← Int.mul_add]
    have hsum : (r + 1) + (r * r - 1) = r * (r + 1) := by
      rw [Int.mul_add, Int.mul_one]; omega
    rw [hf, hsum]
    calc r * (r * r + 1) * (r * (r + 1))
        = r * (r * (r + 1)) * (r * r + 1) := mul_comm_3 r (r * r + 1) (r * (r + 1))
      _ = r * r * (r + 1) * (r * r + 1) := by rw [← Int.mul_assoc r r (r + 1)]
  have h1 : 1 * (ev_1 * ev_1) = L * L := by
    rw [Int.one_mul, h1_eq]
  have hq2_eq : ev_q2 = (r + 1) * (r * r + 1) := by
    have hdiff : ev_q2 = ev_1 - (r + 1) * (r * r * r * r - 1) := rfl
    rw [hdiff, h1_eq]
    simp only [L]
    have hfact : r * r * r * r - 1 = (r * r - 1) * (r * r + 1) := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc]
      omega
    rw [hfact]
    calc r * r * (r + 1) * (r * r + 1) - (r + 1) * ((r * r - 1) * (r * r + 1))
        = (r * r * (r + 1) - (r + 1) * (r * r - 1)) * (r * r + 1) := by
          rw [← Int.mul_assoc (r + 1) (r * r - 1) (r * r + 1), Int.sub_mul]
      _ = (r + 1) * (r * r + 1) := by
          have hlin : r * r * (r + 1) - (r + 1) * (r * r - 1) = r + 1 := by
            rw [Int.mul_comm (r * r) (r + 1), ← Int.mul_sub]
            have : r * r - (r * r - 1) = 1 := by omega
            rw [this, Int.mul_one]
          rw [hlin]
  have hq2 : (r * r * r * r) * (ev_q2 * ev_q2) = L * L := by
    rw [hq2_eq]
    have hL : L = (r * r) * ((r + 1) * (r * r + 1)) := by
      simp only [L, Int.mul_assoc]
    rw [hL]
    have hX : r * r * r * r = (r * r) * (r * r) := by rw [Int.mul_assoc]
    rw [hX]
    exact hsqmul (r * r) ((r + 1) * (r * r + 1))
  exact ⟨hq, h1, hq2⟩
