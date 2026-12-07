-- Prove2me | solution 2 for ZhangYeung.delta_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:04.760486+00:00
-- url     : https://prove2.me/submissions/2cd372c8-3bfe-4b9a-a8b8-36f734ce91bb

module
public import Definitions.hex_2f.hex_f1.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Basic
public import Definitions.hex_3a.hex_43.Def_LeanPool_ZhangYeungInequality_Delta
set_option autoImplicit true
@[expose] public section
public section
open ZhangYeung
open MeasureTheory ProbabilityTheory
open scoped ZhangYeungPFR
variable {Ω : Type*} [MeasurableSpace Ω]
  {S₁ S₂ S₃ S₄ : Type*}
  [MeasurableSpace S₁] [MeasurableSpace S₂]
  [MeasurableSpace S₃] [MeasurableSpace S₄]
theorem solution (Z : Ω → S₁) (U : Ω → S₂) (X : Ω → S₃) (Y : Ω
  → S₄) (μ : Measure Ω) :
    delta Z U X Y μ
      = I[Z : U; μ] - I[Z : U | X; μ] - I[Z : U | Y; μ] := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
