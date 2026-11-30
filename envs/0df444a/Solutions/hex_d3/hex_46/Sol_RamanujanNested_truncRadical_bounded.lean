-- Prove2me | solution 1 for RamanujanNested.truncRadical_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:54.193969+00:00
-- url     : https://prove2.me/submissions/661d0222-55b9-4ba2-8dc2-a30ab7bd510e

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Theorems.hex_bc.hex_c0.Thm_RamanujanNested_rollUp_bounded
public import Theorems.hex_19.hex_df.Thm_RamanujanNested_one_le_rStar

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {A : ℝ} (hA : 0 ≤ A) (N : ℕ) (a : ℕ → ℝ)
    (ha_le : ∀ k, a k ≤ A) :
    0 ≤ truncRadical a N ∧ truncRadical a N ≤ rStar A :=
  rollUp_bounded hA (by norm_num) (one_le_rStar hA) N a ha_le
end RamanujanNested
