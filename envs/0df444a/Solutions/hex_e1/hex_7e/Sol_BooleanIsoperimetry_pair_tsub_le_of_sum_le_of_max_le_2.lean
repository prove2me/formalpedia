-- Prove2me | solution 2 for BooleanIsoperimetry.pair_tsub_le_of_sum_le_of_max_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:47.008276+00:00
-- url     : https://prove2.me/submissions/43b50336-11c8-474c-981d-3f0ad1ce8409

module
public import Definitions.hex_cc.hex_3b.Def_LeanPool_BooleanIsoperimetry_KruskalKatona
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Definitions.hex_76.hex_50.Def_LeanPool_BooleanIsoperimetry_LayerWindows
set_option autoImplicit true
@[expose] public section
public section
open BooleanIsoperimetry
open Finset
theorem solution {a b a' b' c : ℕ}
    (hsum : a + b ≤ a' + b') (hmax : max a b ≤ max a' b') :
    (a - c) + (b - c) ≤ (a' - c) + (b' - c) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
