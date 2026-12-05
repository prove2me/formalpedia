-- Prove2me | solution 1 for GlobalTheory.SecLift.integral_four
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:29:02.147274+00:00
-- url     : https://prove2.me/submissions/54174e8d-0ef3-455e-b46a-daf511aff927

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SecLift
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
theorem solution {X : Type} [MeasurableSpace X] {μ : Measure X} {f1 f2 f3 f4 : X → ℂ} (i1 : Integrable f1 μ)
    (i2 : Integrable f2 μ) (i3 : Integrable f3 μ) (i4 : Integrable f4 μ) (a : ℂ := Complex.I) :
    ∫ g, (f1 g - f2 g - a * f3 g + a * f4 g) ∂μ =
      ∫ g, f1 g ∂μ - ∫ g, f2 g ∂μ - a * ∫ g, f3 g ∂μ + a * ∫ g, f4 g ∂μ := by
  have j1 : Integrable (fun g => f1 g - f2 g) μ := i1.sub i2
  have j2 : Integrable (fun g => f1 g - f2 g - a * f3 g) μ := j1.sub (i3.const_mul a)
  rw [integral_add j2 (i4.const_mul a), integral_sub j1 (i3.const_mul a), integral_sub i1 i2, integral_const_mul,
    integral_const_mul]
