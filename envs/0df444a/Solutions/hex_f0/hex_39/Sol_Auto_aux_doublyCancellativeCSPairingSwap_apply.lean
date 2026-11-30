-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSPairingSwap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:52.848755+00:00
-- url     : https://prove2.me/submissions/b610ad76-1f2b-451c-a205-5c35d2043bd0

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_68.hex_76.Thm_Auto_aux_doublyCancellativeCSPairingScalarSwap_apply
public import Theorems.hex_c9.hex_c7.Thm_Auto_aux_doublyCancellativeTailEquiv_apply_zero
public import Theorems.hex_6d.hex_d0.Thm_Auto_aux_doublyCancellativeTailEquiv_symm_const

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
    (y : RealVector (k + 1) × RealVector (k + 1)) (t : ℝ)
    (z : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeCSPairingSwap k (y, (t, z)) =
      (y, (coordinateSum z, fun _ : Fin (k + 1 + 1 - (k + 1)) => t)) := by
  unfold aux_doublyCancellativeCSPairingSwap aux_doublyCancellativePairEquiv
    aux_doublyCancellativeTailEquiv
  change
    ((MeasurableEquiv.refl (RealVector (k + 1) × RealVector (k + 1))).prodCongr
      ((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 1 => ℝ)
          (finCongr (Nat.add_sub_cancel_left (k + 1) 1))))).symm
      (aux_doublyCancellativeCSPairingScalarSwap k
        (y, (t, aux_doublyCancellativeTailEquiv k z))) = _
  rw [aux_doublyCancellativeCSPairingScalarSwap_apply]
  change (y, ((aux_doublyCancellativeTailEquiv k z) 0,
    (aux_doublyCancellativeTailEquiv k).symm (fun _ : Fin 1 => t))) = _
  rw [aux_doublyCancellativeTailEquiv_apply_zero,
    aux_doublyCancellativeTailEquiv_symm_const]
end Auto
