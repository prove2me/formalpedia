-- Prove2me | solution 1 for P2M_SPP_s__spec_e1afc8f96699
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:06:08.698351+00:00
-- url     : https://prove2.me/submissions/39620d96-c8e4-4124-b75e-2e21543646ce

import Mathlib
import Definitions.hex_d1.hex_d5.Def_MillerRabin_Mathlib_Data_Fintype_Units
import Definitions.hex_53.hex_2a.Def_MillerRabin_Mathlib_Algebra_Group_Subgroup_Lattice
import Definitions.hex_f3.hex_a3.Def_MillerRabin_FermatProbable
import Definitions.hex_6d.hex_fe.Def_MillerRabin_Lemmas
import Definitions.hex_70.hex_bd.Def_MillerRabin_Val2
import Definitions.hex_be.hex_66.Def_MillerRabin_StrongProbable
import Theorems.hex_46.hex_b4.Thm_P2M_ZMod_fst_chineseRemainder__e38dff19d888
import Theorems.hex_cd.hex_5f.Thm_P2M_ZMod_snd_chineseRemainder__54cb5b0df9be
import Theorems.hex_5c.hex_89.Thm_P2M_ZMod_unitsMap_chineseRemainder__symm__ebf12eca55d4
import Theorems.hex_84.hex_53.Thm_P2M_ZMod_unitsMap_chineseRemainder__symm_e0b61d79a158
import Theorems.hex_63.hex_71.Thm_Subgroup_mem_closure_neg_one
import Theorems.hex_9c.hex_9a.Thm_ZMod_fst_chineseRemainder
import Theorems.hex_2a.hex_dc.Thm_ZMod_snd_chineseRemainder
import Theorems.hex_68.hex_88.Thm_ZMod_unitsMap_neg
import Theorems.hex_b3.hex_dc.Thm_odd_oddPart
attribute [local simp] P2M_ZMod_fst_chineseRemainder__e38dff19d888
attribute [local simp] P2M_ZMod_snd_chineseRemainder__54cb5b0df9be
attribute [local simp] P2M_ZMod_unitsMap_chineseRemainder__symm__ebf12eca55d4
attribute [local simp] P2M_ZMod_unitsMap_chineseRemainder__symm_e0b61d79a158
attribute [local simp] Subgroup.mem_closure_neg_one
attribute [local simp] ZMod.fst_chineseRemainder
attribute [local simp] ZMod.snd_chineseRemainder
attribute [local simp] ZMod.unitsMap_neg



set_option autoImplicit false
open Nat
open SPP
open Subgroup
variable {n : ℕ}
namespace SPP
theorem _root_.solution (n) [Fact (1 < n)] : ∃ a : (ZMod n)ˣ, a ^ (2 ^ s₀ n * oddPart (n - 1)) = -1 :=
  findGreatest_spec (P := fun s ↦ ∃ a, a ^ (2 ^ s * oddPart (n - 1)) = -1) (Nat.zero_le _) <| by
    use -1
    simp [odd_oddPart.neg_one_pow]
end SPP
