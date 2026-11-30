-- Prove2me | solution 1 for RamanujanNested.targetRadical_gap_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:26.262301+00:00
-- url     : https://prove2.me/submissions/6ffa2416-3df1-4776-842a-88e4b49fc843

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Theorems.hex_2b.hex_58.Thm_RamanujanNested_targetCoeff_nonneg
public import Theorems.hex_a0.hex_6b.Thm_RamanujanNested_targetRadical_gap_step

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) :
    ∀ d : ℕ, t - rollUp (fun _ => targetCoeff t) T d ≤
      (targetCoeff t / t) ^ d * (t - T) := by
  intro d
  induction d with
  | zero =>
    have h0 : rollUp (fun _ => targetCoeff t) T 0 = T := rfl
    simp [h0]
  | succ n ih =>
    have hstep := targetRadical_gap_step ht hT0 hTt n
    have hratio_nonneg : 0 ≤ targetCoeff t / t :=
      div_nonneg (targetCoeff_nonneg ht) (le_trans zero_le_one ht)
    calc t - rollUp (fun _ => targetCoeff t) T (n + 1)
        ≤ (targetCoeff t / t) * (t - rollUp (fun _ => targetCoeff t) T n) := hstep
      _ ≤ (targetCoeff t / t) * ((targetCoeff t / t) ^ n * (t - T)) := by
          apply mul_le_mul_of_nonneg_left ih hratio_nonneg
      _ = (targetCoeff t / t) ^ (n + 1) * (t - T) := by ring
end RamanujanNested
