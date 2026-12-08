-- Prove2me | solution 3 for Auto.aux_dyadicPairChain_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:36.874991+00:00
-- url     : https://prove2.me/submissions/22949b2d-f347-48ea-a9cc-ac81871f6a17

module
public import Mathlib
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal
theorem solution {J : ℕ} {k : ℤ} (x : aux_dyadicInterval k) :
    aux_dyadicPairChain J k x 0 = aux_dyadicLowerPoint k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold aux_dyadicPairChain; try unfold aux_dyadicLowerPoint; first | rfl | simp_all | ring | omega | grind | aesop)
