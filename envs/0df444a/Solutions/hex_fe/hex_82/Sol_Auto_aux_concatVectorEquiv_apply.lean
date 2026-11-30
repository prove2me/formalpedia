-- Prove2me | solution 1 for Auto.aux_concatVectorEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:51:16.760432+00:00
-- url     : https://prove2.me/submissions/84280e60-93aa-4353-8157-06c0df2b85fb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n)
    (u : RealVector k) (v : RealVector (n - k)) :
    aux_concatVectorEquiv n k hkn (u, v) = concatVector n k hkn u v := by
  funext i
  by_cases hi : i.1 < k
  · let j : Fin k := ⟨i.1, hi⟩
    have he : aux_concatIndexEquiv n k hkn (Sum.inl j) = i := by
      apply Fin.ext
      simp [aux_concatIndexEquiv, j]
    rw [← he]
    change
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ)
        (aux_concatIndexEquiv n k hkn)
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin k ⊕ Fin (n - k) => ℝ)).symm (u, v)))
        (aux_concatIndexEquiv n k hkn (Sum.inl j)) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change u j = _
    simp [aux_concatIndexEquiv, concatVector, j, hi]
  · let j : Fin (n - k) := ⟨i.1 - k, by omega⟩
    have he : aux_concatIndexEquiv n k hkn (Sum.inr j) = i := by
      apply Fin.ext
      simp [aux_concatIndexEquiv, j]; omega
    rw [← he]
    change
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ)
        (aux_concatIndexEquiv n k hkn)
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin k ⊕ Fin (n - k) => ℝ)).symm (u, v)))
        (aux_concatIndexEquiv n k hkn (Sum.inr j)) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change v j = concatVector n k hkn u v
      (aux_concatIndexEquiv n k hkn (Sum.inr j))
    unfold concatVector
    have hnot : ¬ (aux_concatIndexEquiv n k hkn (Sum.inr j)).1 < k := by
      simp [aux_concatIndexEquiv, j]
    rw [dif_neg hnot]
    apply congrArg v
    apply Fin.ext
    simp [aux_concatIndexEquiv, j]
end Auto
