-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:28.010908+00:00
-- url     : https://prove2.me/submissions/ac073461-f309-49e3-b884-bacef295c941

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_4d.hex_49.Thm_SumsDifferences_pushEntropy_comp_le


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) (l₁ l₂ : List V4) : HL Γ l₁ ≤ HL Γ (l₁ ++ l₂) := by
  have h := pushEntropy_comp_le (pw_nonneg Γ) (fun q => (l₁ ++ l₂).map fun c => form c q)
    (fun y => y.take l₁.length)
  simpa [HL, List.map_append] using h
end SumsDifferences.CoupledForms
