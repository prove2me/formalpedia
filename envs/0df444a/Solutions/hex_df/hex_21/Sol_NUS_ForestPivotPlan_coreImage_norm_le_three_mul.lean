-- Prove2me | solution 1 for NUS.ForestPivotPlan.coreImage_norm_le_three_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:15.690908+00:00
-- url     : https://prove2.me/submissions/e361b23b-d317-4afd-b6a6-651ba2224c9a

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_e2.hex_2f.Thm_NUS_ForestPivotPlan_coreImage_norm_le_rank_mul

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) (hR : 0 ≤ R)
    (v : V) : (∑ c : C, |plan.coreImage v c|) ≤ 3 * R := by
  calc
    (∑ c : C, |plan.coreImage v c|) ≤ (plan.rank (some v) : ℤ) * R :=
      plan.coreImage_norm_le_rank_mul hR v
    _ ≤ 3 * R := mul_le_mul_of_nonneg_right (by exact_mod_cast plan.rank_le_three v) hR
end NUS.ForestPivotPlan
