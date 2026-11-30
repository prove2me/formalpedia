-- Prove2me | solution 1 for Auto.aux_doublyCancellativeTailEquiv_apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:03.624563+00:00
-- url     : https://prove2.me/submissions/84a538d8-574f-46cb-957d-6cd50a6d6efd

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
theorem _root_.solution (k : ℕ)
    (z : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeTailEquiv k z 0 = coordinateSum z := by
  let e : Fin (k + 1 + 1 - (k + 1)) ≃ Fin 1 :=
    finCongr (Nat.add_sub_cancel_left (k + 1) 1)
  let i0 : Fin (k + 1 + 1 - (k + 1)) := e.symm 0
  have hei : e i0 = 0 := e.apply_symm_apply 0
  rw [← hei]
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 1 => ℝ) e z) (e i0) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  unfold coordinateSum
  symm
  rw [Finset.sum_eq_single i0]
  · intro i _ hi
    exfalso
    apply hi
    apply Fin.ext
    omega
  · simp
end Auto
