-- Prove2me | Theorems.hex_23.hex_37.Thm_Auto_aux_formPosTarget_piUnique
-- name    : Auto.aux_formPosTarget_piUnique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:18:08.226078+00:00
-- url     : https://prove2.me/theorems/23376f18-78c9-5715-81c8-294a45f84a3c
-- title:
--   Auto: aux form Pos Target pi Unique
-- statement:
--   The Auto construction uses the aux form Pos Target pi Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L983-L995
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L983-L995

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_formPosTarget_piUnique (d : ℕ) (Psi : MKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (x : RealVector (d + 1)) (u : RealVector 1 × RealVector 1) :
    aux_formPosTarget d Psi F
      (x, ((MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).prodCongr
        (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) u)) =
      Psi u * aux_formPosFiber d F x (u.1 0) * aux_formPosFiber d F x (u.2 0) := by sorry
