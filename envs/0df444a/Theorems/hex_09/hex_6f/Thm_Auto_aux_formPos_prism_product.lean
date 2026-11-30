-- Prove2me | Theorems.hex_09.hex_6f.Thm_Auto_aux_formPos_prism_product
-- name    : Auto.aux_formPos_prism_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:14:58.200167+00:00
-- url     : https://prove2.me/theorems/096f52d1-d9d6-5cbb-91ca-1062c6f14df4
-- title:
--   Auto: aux form Pos prism product
-- statement:
--   The one-prism product expanded into its two corners.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L824-L858
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L824-L858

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

theorem Auto.aux_formPos_prism_product (d : ℕ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
    (∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
      F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
        (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) p.1 p.2 h i)) =
      (∏ i : Fin (d + 1),
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => p.1.1 0)
            (eraseVector i p.2))) *
      (∏ i : Fin (d + 1),
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => p.1.2 0)
            (eraseVector i p.2))) := by sorry
