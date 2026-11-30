-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonTContinuation.eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:58:12.421284+00:00
-- url     : https://prove2.me/submissions/448ff5f9-e6aa-4f46-9f8e-a11661197db1

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonTContinuation
theorem _root_.solution {z : ι → ℂ} {G H : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonTContinuation z G) (hH : IsRegCarlsonTContinuation z H) :
    G = H :=
  IsRegCarlsonContinuation.eq hG hH
end IsRegCarlsonTContinuation
end DirichletTransform
