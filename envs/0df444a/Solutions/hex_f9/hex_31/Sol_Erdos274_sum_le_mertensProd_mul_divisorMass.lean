-- Prove2me | solution 1 for Erdos274.sum_le_mertensProd_mul_divisorMass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:16.950869+00:00
-- url     : https://prove2.me/submissions/5a91b13d-2f87-4cdf-80bf-32763b354737

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Theorems.hex_18.hex_a3.Thm_Erdos274_mertensProd_nonneg
public import Theorems.hex_80.hex_e1.Thm_Erdos274_le_mertensProd_mul_totient
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_4f.hex_27.Thm_Erdos274_mass_mono
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {R : Finset ℕ} (hR : ∀ s ∈ R, 0 < s ∧ s.primeFactors ⊆ Q) :
    ∑ s ∈ R, (s : ℚ) ≤ mertensProd Q * divisorMass R := by
  have hRD : R ⊆ divisorClosure R := by
    intro s hs
    exact Finset.mem_biUnion.mpr
      ⟨s, hs, Nat.mem_divisors.mpr ⟨dvd_rfl, (hR s hs).1.ne'⟩⟩
  calc ∑ s ∈ R, (s : ℚ) ≤ ∑ s ∈ R, mertensProd Q * s.totient :=
        Finset.sum_le_sum fun s hs ↦ le_mertensProd_mul_totient hQ (hR s hs).2
    _ = mertensProd Q * (mass R : ℚ) := by
        rw [← Finset.mul_sum]
        simp [mass]
    _ ≤ mertensProd Q * divisorMass R := by
        apply mul_le_mul_of_nonneg_left _ (mertensProd_nonneg hQ)
        exact_mod_cast mass_mono hRD
end Erdos274
