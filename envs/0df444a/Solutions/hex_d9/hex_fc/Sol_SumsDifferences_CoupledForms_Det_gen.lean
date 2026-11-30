-- Prove2me | solution 1 for SumsDifferences.CoupledForms.Det.gen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:49.299824+00:00
-- url     : https://prove2.me/submissions/bcc7701b-5eb0-42c3-9178-e624306bf3ed

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_e8.hex_e5.Thm_SumsDifferences_CoupledForms_form_add
public import Theorems.hex_1f.hex_27.Thm_SumsDifferences_CoupledForms_form_lc
public import Theorems.hex_be.hex_a8.Thm_SumsDifferences_CoupledForms_rep_eq

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
namespace Det
theorem _root_.solution {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l : List V4} {f : V4} (m m₁ m₂ : List ℤ) (a b c e : ℤ)
    (hf : f = lc m l + (a, b, c, e))
    (h₁ : (a = 0 ∧ b = 0) ∨ lc m₁ l = (1, -1, 0, 0))
    (h₂ : (c = 0 ∧ e = 0) ∨ lc m₂ l = (0, 0, 1, -1)) : Det Γ l f := by
  refine ⟨fun y => lcv m y + a • (rep Γ (lcv m₁ y)).1 + b • (rep Γ (lcv m₁ y)).2
      + c • (rep Γ (lcv m₂ y)).1 + e • (rep Γ (lcv m₂ y)).2, fun q hq => ?_⟩
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
  set y := l.map fun c => form c q with hy
  set R1 := rep Γ (lcv m₁ y)
  set R2 := rep Γ (lcv m₂ y)
  have k1 : a • R1.1 + b • R1.2 = a • q.1.1 + b • q.1.2 := by
    rcases h₁ with ⟨rfl, rfl⟩ | h₁
    · simp
    · have : lcv m₁ y = q.1.1 - q.1.2 := by
        rw [hy, ← form_lc, h₁]; simp [form, sub_eq_add_neg]
      simp only [R1, this, rep_eq hinj hq1]
  have k2 : c • R2.1 + e • R2.2 = c • q.2.1 + e • q.2.2 := by
    rcases h₂ with ⟨rfl, rfl⟩ | h₂
    · simp
    · have : lcv m₂ y = q.2.1 - q.2.2 := by
        rw [hy, ← form_lc, h₂]; simp [form, sub_eq_add_neg]
      simp only [R2, this, rep_eq hinj hq2]
  have hform : form ((a, b, c, e) : V4) q = a • q.1.1 + b • q.1.2 + c • q.2.1 + e • q.2.2 := rfl
  show lcv m y + a • R1.1 + b • R1.2 + c • R2.1 + e • R2.2 = form f q
  rw [hf, form_add, form_lc, ← hy, hform]
  calc lcv m y + a • R1.1 + b • R1.2 + c • R2.1 + e • R2.2
      = lcv m y + (a • R1.1 + b • R1.2) + (c • R2.1 + e • R2.2) := by abel
    _ = lcv m y + (a • q.1.1 + b • q.1.2 + c • q.2.1 + e • q.2.2) := by rw [k1, k2]; abel
end Det
end SumsDifferences.CoupledForms
