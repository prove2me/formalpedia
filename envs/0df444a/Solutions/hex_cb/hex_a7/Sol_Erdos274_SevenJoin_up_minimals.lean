-- Prove2me | solution 1 for Erdos274.SevenJoin.up_minimals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:17.877601+00:00
-- url     : https://prove2.me/submissions/f3fcf085-336e-4a9f-9366-fd55d077cc7c

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Theorems.hex_22.hex_bc.Thm_Erdos274_SevenJoin_minimals_subset
public import Theorems.hex_29.hex_59.Thm_Erdos274_SevenJoin_exists_minimals_le

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {ι : Type*}
namespace Erdos274.SevenJoin
theorem _root_.solution (S : Finset (ι → ℕ)) :
    up (minimals S : Set (ι → ℕ)) = up (S : Set (ι → ℕ)) := by
  ext z
  constructor
  · rintro ⟨h, hh, hz⟩
    exact ⟨h, minimals_subset S hh, hz⟩
  · rintro ⟨h, hh, hz⟩
    obtain ⟨m, hm, hmh⟩ := exists_minimals_le hh
    exact ⟨m, hm, hmh.trans hz⟩
end Erdos274.SevenJoin
