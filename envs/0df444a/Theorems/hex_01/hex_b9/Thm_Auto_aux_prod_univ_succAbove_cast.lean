-- Prove2me | Theorems.hex_01.hex_b9.Thm_Auto_aux_prod_univ_succAbove_cast
-- name    : Auto.aux_prod_univ_succAbove_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:15:27.434597+00:00
-- url     : https://prove2.me/theorems/01b91e06-0a16-532d-9ccc-5a2e0a2858ad
-- title:
--   Auto: aux prod univ succ Above cast
-- statement:
--   The Auto construction uses the aux prod univ succ Above cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1075-L1095
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1075-L1095

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_prod_univ_succAbove_cast {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (A : Fin γ.k → ℝ) :
    let hK : γ.k - 1 + 1 = γ.k := Nat.sub_add_cancel γ.one_le_k
    let i' : Fin (γ.k - 1 + 1) := Fin.cast hK.symm i
    let e : Fin (γ.k - 1) → Fin γ.k := fun r => Fin.cast hK (i'.succAbove r)
    (∏ m, A m) = A i * ∏ r : Fin (γ.k - 1), A (e r) := by sorry
