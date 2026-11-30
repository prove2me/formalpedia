-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:56:08.852906+00:00
-- url     : https://prove2.me/submissions/020370f5-b611-46db-8ae1-7b601ec4e207

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_c4.hex_cd.Thm_Auto_aux_measurePreserving_mToKFactor
public import Theorems.hex_8a.hex_f1.Thm_Auto_aux_mToKFactor_eq_mToKPoint

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) :
    MeasurePreserving
      (fun q : (RealVector k × ℝ) × RealVector (k - 1) => mToKPoint k hk q.1 q.2)
      volume volume := by
  cases k with
  | zero => omega
  | succ d =>
    have hhk : hk = Nat.succ_le_succ (Nat.zero_le d) := Subsingleton.elim _ _
    cases hhk
    have hfactor := aux_measurePreserving_mToKFactor d
    have hfactor_eq : aux_mToKFactor d =
        fun q : (RealVector (d + 1) × ℝ) × RealVector d =>
          mToKPoint (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) q.1 q.2 := by
      funext q
      exact aux_mToKFactor_eq_mToKPoint d q
    rw [hfactor_eq] at hfactor
    convert hfactor using 1 <;> rfl
end Auto
