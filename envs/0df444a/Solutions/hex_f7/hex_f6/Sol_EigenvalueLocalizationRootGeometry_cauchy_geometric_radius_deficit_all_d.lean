-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.cauchy_geometric_radius_deficit_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:07:47.659984+00:00
-- url     : https://prove2.me/submissions/850cd54e-1683-49dc-9ddd-6926b027ae3b

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_83.hex_da.Thm_EigenvalueLocalizationRootGeometry_pos_pow_int
import Theorems.hex_3f.hex_e0.Thm_EigenvalueLocalizationRootGeometry_sum0_le

open EigenvalueLocalizationRootGeometry

theorem solution (a : Nat → Int) (M : Int) (d : Nat)
    (hM : 0 < M) (hb : ∀ k, k < d → absInt (a k) ≤ M) :
    let R := 1 + M;
    (R - 1) * R ^ d - M * (R ^ d - 1) = M ∧
    M * sum0 (fun k => R ^ k) d = R ^ d - 1 ∧
    sum0 (fun k => absInt (a k) * R ^ k) d < R ^ d := by
  dsimp only
  have hgeom : ∀ m : Nat, M * sum0 (fun k => (1 + M) ^ k) m = (1 + M) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp [sum0]
    | succ r ihr =>
      rw [sum0]
      have hpow : (1 + M) ^ (r + 1) = (1 + M) ^ r * (1 + M) := by grind
      rw [hpow]; grind
  have hle : sum0 (fun k => absInt (a k) * (1 + M) ^ k) d ≤ sum0 (fun k => M * (1 + M) ^ k) d :=
    sum0_le d (fun k hk => Int.mul_le_mul_of_nonneg_right (hb k hk) (by
      have := pos_pow_int (1 + M) (by omega) k; omega))
  have hmul : sum0 (fun k => M * (1 + M) ^ k) d = M * sum0 (fun k => (1 + M) ^ k) d := by
    clear hle hb
    induction d with
    | zero => simp [sum0]
    | succ r ihr => rw [sum0, sum0, ihr]; grind
  have hg := hgeom d
  refine ⟨by grind, hg, by omega⟩
