-- Prove2me | solution 1 for DirichletTransform.carlsonRIntegral_eq_carlsonRLaplaceIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:36:18.594658+00:00
-- url     : https://prove2.me/submissions/38f60045-13e9-4cf0-b70b-4a86cc8d9272

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Definitions.hex_83.hex_9b.Def_Carlson_R_Laplace
public import Theorems.hex_ad.hex_7d.Thm_DirichletTransform_carlsonRLaplaceIntegral_eq_Gamma_mul_reg
public import Theorems.hex_f1.hex_28.Thm_DirichletTransform_regCarlsonRIntegral_eq_regCarlsonRLaplaceIntegral
public import Theorems.hex_f0.hex_08.Thm_DirichletTransform_carlsonRIntegral_eq_Gamma_mul_reg


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {a : ℂ} (ha : 0 < a.re) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    carlsonRIntegral (-a) b z = carlsonRLaplaceIntegral a b z := by
  rw [carlsonRIntegral_eq_Gamma_mul_reg,
    carlsonRLaplaceIntegral_eq_Gamma_mul_reg,
    regCarlsonRIntegral_eq_regCarlsonRLaplaceIntegral ha hb hz]
end DirichletTransform
