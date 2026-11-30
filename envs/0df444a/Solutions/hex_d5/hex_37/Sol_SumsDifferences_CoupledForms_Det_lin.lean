-- Prove2me | solution 1 for SumsDifferences.CoupledForms.Det.lin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:17.690742+00:00
-- url     : https://prove2.me/submissions/ad48c51c-448f-4776-b68c-2aab6c702bf9

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_1f.hex_27.Thm_SumsDifferences_CoupledForms_form_lc

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]
namespace SumsDifferences.CoupledForms
namespace Det
theorem _root_.solution {Γ : Finset (G × G)} {l : List V4} {f : V4} (m : List ℤ) (hf : f = lc m l) :
    Det Γ l f :=
  ⟨fun y => lcv m y, fun q _ => by rw [hf, form_lc]⟩
end Det
end SumsDifferences.CoupledForms
