-- Prove2me | Theorems.hex_34.hex_05.Thm_Auto_aux_whitney_residue_sum
-- name    : Auto.aux_whitney_residue_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:38.054597+00:00
-- url     : https://prove2.me/theorems/3405a20a-e150-4ccf-a5e9-529a7f98ae76
-- title:
--   Auto: aux whitney residue sum
-- statement:
--   The Auto construction uses the aux whitney residue sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5594-L5631
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5594-L5631

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_residue_sum {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (J : ℕ) :
    (∑ j ∈ Finset.range J, f j) =
      ∑ s : Fin 11, ∑ q ∈ Finset.range ((J + 10 - s.1) / 11),
        f (11 * q + s.1) := by sorry
