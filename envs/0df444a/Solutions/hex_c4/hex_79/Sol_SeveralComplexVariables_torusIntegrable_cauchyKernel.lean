-- Prove2me | solution 1 for SeveralComplexVariables.torusIntegrable_cauchyKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:33:57.829098+00:00
-- url     : https://prove2.me/submissions/d69b743f-532f-484e-b9f6-36229f8e313c

module
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Theorems.hex_db.hex_ec.Thm_SeveralComplexVariables_torusIntegrable_cauchyKernelWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {f : (Fin n → ℂ) → E}
    {c w : Fin n → ℂ} {R : ℝ} (hR : 0 < R) (hw : ∀ i, ‖w i - c i‖ < R)
    (hfc : ContinuousOn f (closedPolydisc c R)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i)⁻¹) • f z) c (fun _ => R) :=
  torusIntegrable_cauchyKernelWithRadii (fun _ => hR) hw hfc
end SeveralComplexVariables
