-- Prove2me | solution 3 for ZhangYeung.delta_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:29.588125+00:00
-- url     : https://prove2.me/submissions/35cfd665-497d-4840-bd8c-8ba4977e49c2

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
