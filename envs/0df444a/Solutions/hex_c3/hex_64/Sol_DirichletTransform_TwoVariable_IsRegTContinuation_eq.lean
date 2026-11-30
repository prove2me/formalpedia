-- Prove2me | solution 1 for DirichletTransform.TwoVariable.IsRegTContinuation.eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:05:59.70667+00:00
-- url     : https://prove2.me/submissions/2385873a-88fd-4dde-8e5b-7d5ddc99afc1

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq
public import Theorems.hex_d8.hex_22.Thm_DirichletTransform_IsRegCarlsonTContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
namespace IsRegTContinuation
theorem _root_.solution {x y : ℂ} {G H : (Fin 2 → ℂ) → ℂ}
    (hG : IsRegTContinuation x y G) (hH : IsRegTContinuation x y H) : G = H :=
  DirichletTransform.IsRegCarlsonTContinuation.eq hG hH
end IsRegTContinuation
end DirichletTransform.TwoVariable
