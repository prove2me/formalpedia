-- Prove2me | solution 1 for MohP3.radical_Q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:24:58.304571+00:00
-- url     : https://prove2.me/submissions/4371330c-ca02-436f-9cab-79eba14014a3

module
public import Definitions.hex_e5.hex_3a.Def_MohP3_Kernel
public import Definitions.hex_3f.hex_86.Def_MohP3_Global
public import Theorems.hex_39.hex_95.Thm_MohP3_P_radical
public import Theorems.hex_27.hex_bd.Thm_MohP3_Gen_P_sq_le_Q
public import Theorems.hex_a8.hex_b7.Thm_MohP3_Gen_Q_le_P
public import Theorems.hex_2b.hex_79.Thm_MohP3_P_sq_le_Q
public import Theorems.hex_9c.hex_99.Thm_MohP3_Q_le_P


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
namespace MohP3
theorem _root_.solution : Ideal.radical Q = P := by
  refine le_antisymm ?_ ?_
  · calc Q.radical ≤ P.radical := Ideal.radical_mono Q_le_P
      _ = P := P_radical
  · intro a ha
    exact ⟨2, P_sq_le_Q (Ideal.pow_mem_pow ha 2)⟩
end MohP3
