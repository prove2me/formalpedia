-- Prove2me | solution 1 for P010.coreIndices_toFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T19:50:42.762939+00:00
-- url     : https://prove2.me/submissions/b54a33c4-8fb3-4dbe-a6fa-e4be0d3d9229

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
public import Theorems.hex_83.hex_0f.Thm_P010_small_intermediate_partition
public import Theorems.hex_bf.hex_d7.Thm_Nat_Prime_maxPrimeFac_eq_self
public import Theorems.hex_6c.hex_13.Thm_Nat_maxPrimeFac_eq_self_iff
public import Theorems.hex_cc.hex_b7.Thm_Nat_maxPrimeFac_one
public import Theorems.hex_63.hex_52.Thm_Nat_maxPrimeFac_pow
public import Theorems.hex_b7.hex_a4.Thm_Nat_maxPrimeFac_zero
public import Theorems.hex_30.hex_4d.Thm_Nat_one_le_maxPrimeFac_iff
public import Theorems.hex_62.hex_fc.Thm_Nat_one_lt_maxPrimeFac_iff
attribute [local simp] Nat.Prime.maxPrimeFac_eq_self
attribute [local simp] Nat.maxPrimeFac_eq_self_iff
attribute [local simp] Nat.maxPrimeFac_one
attribute [local simp] Nat.maxPrimeFac_pow
attribute [local simp] Nat.maxPrimeFac_zero
attribute [local simp] Nat.one_le_maxPrimeFac_iff
attribute [local simp] Nat.one_lt_maxPrimeFac_iff



set_option autoImplicit true
@[expose] public section
public section
open P010
namespace P010
theorem _root_.solution (n : ℕ) (hn : 12 ≤ n) :
    (coreIndices n).toFinset = (n / 3).primesLE := by
  classical
  have hthree : 3 ∈ (n / 4).primesLE :=
    Nat.mem_primesLE.mpr ⟨by omega, by norm_num⟩
  have hclean : insert 3 ((n / 4).primesLE.erase 3) =
      (n / 4).primesLE := Finset.insert_erase hthree
  rw [coreIndices]
  simp only [List.toFinset_cons, List.toFinset_append,
    Finset.toList_toFinset]
  rw [← Finset.insert_union]
  rw [hclean]
  exact small_intermediate_partition n
end P010
