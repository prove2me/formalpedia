-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_Y1X2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:53.932906+00:00
-- url     : https://prove2.me/submissions/a371bc90-b7b2-49f3-829c-6de3c12da791

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_1a.hex_a9.Thm_SumsDifferences_CoupledForms_HL_single
public import Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
public import Theorems.hex_60.hex_c8.Thm_SumsDifferences_CoupledEntropy_pushWeight_add_eq_mul
public import Theorems.hex_09.hex_54.Thm_SumsDifferences_CoupledEntropy_pushWeight_fst_eq_margFst
public import Theorems.hex_6e.hex_ad.Thm_SumsDifferences_CoupledEntropy_pushWeight_snd_eq_margSnd


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) :
    HL Γ [(0, 1, 1, 0)] = ent (margFst Γ * margSnd Γ) := by
  rw [HL_single]
  have e : (form ((0, 1, 1, 0) : V4) : (G × G) × (G × G) → G) = fun q => q.1.2 + q.2.1 := by
    funext q; simp [form]
  rw [e, mul_comm]
  exact pushEntropy_eq_ent (pushWeight_add_eq_mul (F₁ := Prod.snd) (F₂ := Prod.fst)
    (pushWeight_snd_eq_margSnd Γ) (pushWeight_fst_eq_margFst Γ))
end SumsDifferences.CoupledForms
