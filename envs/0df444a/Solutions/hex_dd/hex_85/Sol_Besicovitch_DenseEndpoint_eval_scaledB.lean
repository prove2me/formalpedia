-- Prove2me | solution 1 for Besicovitch.DenseEndpoint.eval_scaledB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:19.331731+00:00
-- url     : https://prove2.me/submissions/85a31a40-4265-4362-aa40-e952c1f6714a

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_bd.hex_df.Thm_Besicovitch_DenseBivariatePolynomial_eval_add
public import Theorems.hex_1f.hex_fd.Thm_Besicovitch_DenseBivariatePolynomial_eval_constant
public import Theorems.hex_5e.hex_06.Thm_Besicovitch_DenseBivariatePolynomial_eval_scale
public import Theorems.hex_b0.hex_e8.Thm_Besicovitch_DenseBivariatePolynomial_eval_second
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
public import Theorems.hex_55.hex_61.Thm_Besicovitch_DenseUnivariate_eval_scale


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
namespace DenseEndpoint
theorem _root_.solution (u : EndpointCertificateSpace) :
    DenseBivariatePolynomial.eval DenseEndpoint.scaledB (u 0) (u 1) =
      endpointCertificateB u := by
  simp [DenseEndpoint.scaledB, endpointCertificateB, DenseBivariatePolynomial.eval_add,
    DenseBivariatePolynomial.eval_scale, DenseBivariatePolynomial.eval_constant,
    DenseBivariatePolynomial.eval_second]
end DenseEndpoint
end Besicovitch
