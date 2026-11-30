-- Prove2me | solution 1 for UlmsTheorem.smul_p_pOrder_le_of_le_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:57:58.260245+00:00
-- url     : https://prove2.me/submissions/38711f6f-a8f4-4ee4-abb5-c1622ec2a78e

module
public import Definitions.hex_12.hex_4b.Def_LeanPool_UlmsTheorem_PGroups_Heights
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_4a.hex_4e.Def_LeanPool_UlmsTheorem_Ulm_Pure
public import Theorems.hex_44.hex_62.Thm_UlmsTheorem_pOrder_zero
public import Theorems.hex_6e.hex_57.Thm_UlmsTheorem_smul_eq_zero_iff_le_pOrder
public import Theorems.hex_f8.hex_67.Thm_UlmsTheorem_mem_pImage
public import Theorems.hex_5b.hex_90.Thm_UlmsTheorem_mem_ulmSubgroup_add_one_iff
public import Theorems.hex_ef.hex_a3.Thm_UlmsTheorem_pHeight_zero
public import Theorems.hex_45.hex_65.Thm_UlmsTheorem_ulmSubgroup_zero
attribute [local simp] UlmsTheorem.mem_pImage
attribute [local simp] UlmsTheorem.mem_ulmSubgroup_add_one_iff
attribute [local simp] UlmsTheorem.pHeight_zero
attribute [local simp] UlmsTheorem.ulmSubgroup_zero


attribute [local simp] UlmsTheorem.pOrder_zero

set_option autoImplicit true
@[expose] public section
public section
open UlmsTheorem
open Ordinal
universe u
variable (p : ℕ)
variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]
namespace UlmsTheorem
theorem _root_.solution {x : G} {n : ℕ} (h : pOrder p x ≤ n + 1) :
    pOrder p (p • x) ≤ n :=
  (smul_eq_zero_iff_le_pOrder (p := p) (x := p • x) n).1 <| by
    simpa [pow_succ, mul_smul] using
      (smul_eq_zero_iff_le_pOrder (p := p) (x := x) (n + 1)).2 h
end UlmsTheorem
