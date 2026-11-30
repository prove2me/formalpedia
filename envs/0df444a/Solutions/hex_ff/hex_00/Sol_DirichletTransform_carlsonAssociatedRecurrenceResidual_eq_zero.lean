-- Prove2me | solution 1 for DirichletTransform.carlsonAssociatedRecurrenceResidual_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:44:46.029619+00:00
-- url     : https://prove2.me/submissions/5e8068db-f5d7-4c30-a035-01be215a21f8

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Theorems.hex_1b.hex_76.Thm_DirichletTransform_carlsonAssociatedRecurrenceResidual_eq_zero_of_strip
public import Theorems.hex_65.hex_fa.Thm_DirichletTransform_carlsonAssociatedRecurrenceResidual_eq_zero_in_strip

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    (a : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    carlsonAssociatedRecurrenceResidual a b z = 0 :=
  carlsonAssociatedRecurrenceResidual_eq_zero_of_strip hz
    (fun _ c hc hw hc' =>
      carlsonAssociatedRecurrenceResidual_eq_zero_in_strip hc hz hw hc') a hb
end DirichletTransform
