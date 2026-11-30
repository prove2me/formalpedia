-- Prove2me | solution 1 for DirichletTransform.regCarlsonLIntegral_smul_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:10:28.229756+00:00
-- url     : https://prove2.me/submissions/a738a744-e4b8-498f-ba60-33dff0f9ed1e

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Theorems.hex_2e.hex_df.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_L
public import Theorems.hex_07.hex_f6.Thm_DirichletTransform_regCarlsonRIntegral_smul_of_pos


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain)
    {a : ℝ} (ha : 0 < a) :
    regCarlsonLIntegral t b (fun i => (a : ℂ) * z i) =
      (a : ℂ) ^ t * (regCarlsonLIntegral t b z + regCarlsonRIntegral t b z * log (a : ℂ)) := by
  have h := hasDerivAt_regCarlsonRIntegral_L t hb (carlsonRVariableDomain_smul_pos hz ha)
  have heq : (fun s => regCarlsonRIntegral s b (fun i => (a : ℂ) * z i)) =
      (fun s => (a : ℂ) ^ s * regCarlsonRIntegral s b z) :=
    funext fun s => regCarlsonRIntegral_smul_of_pos s hz ha
  rw [heq] at h
  have hp : HasDerivAt (fun s : ℂ => (a : ℂ) ^ s)
      ((a : ℂ) ^ t * log (a : ℂ)) t :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl (ofReal_ne_zero.mpr ha.ne'))).hasDerivAt
  have H := h.unique (hp.mul (hasDerivAt_regCarlsonRIntegral_L t hb hz))
  linear_combination H
end DirichletTransform
