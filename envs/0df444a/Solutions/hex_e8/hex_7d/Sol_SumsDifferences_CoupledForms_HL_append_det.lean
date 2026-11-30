-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_append_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:42.798974+00:00
-- url     : https://prove2.me/submissions/16d3f729-a497-46c2-8ab1-fd719c0436cf

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_7b.hex_8f.Thm_SumsDifferences_CoupledForms_HL_eq_of_det
public import Theorems.hex_5e.hex_62.Thm_SumsDifferences_CoupledForms_Det_mem

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} {l₁ l₂ : List V4} (h : ∀ f ∈ l₂, Det Γ l₁ f) :
    HL Γ (l₁ ++ l₂) = HL Γ l₁ :=
  HL_eq_of_det (fun f hf => Det.mem (List.mem_append_left _ hf)) fun f hf => by
    rcases List.mem_append.mp hf with h' | h'
    · exact Det.mem h'
    · exact h f h'
end SumsDifferences.CoupledForms
