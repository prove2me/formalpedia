-- Prove2me | solution 1 for Besicovitch.DenseEndpoint.eval_balance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:55.88583+00:00
-- url     : https://prove2.me/submissions/f6fff3e6-528c-4ef0-b287-0ca12a639ffe

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_82.hex_93.Thm_Besicovitch_DenseEndpoint_eval_scaledS
public import Theorems.hex_dd.hex_85.Thm_Besicovitch_DenseEndpoint_eval_scaledB
public import Theorems.hex_bd.hex_df.Thm_Besicovitch_DenseBivariatePolynomial_eval_add
public import Theorems.hex_1f.hex_fd.Thm_Besicovitch_DenseBivariatePolynomial_eval_constant
public import Theorems.hex_5b.hex_07.Thm_Besicovitch_DenseBivariatePolynomial_eval_mul
public import Theorems.hex_ef.hex_6c.Thm_Besicovitch_DenseBivariatePolynomial_eval_neg
public import Theorems.hex_93.hex_f2.Thm_Besicovitch_DenseBivariatePolynomial_eval_pow
public import Theorems.hex_5e.hex_06.Thm_Besicovitch_DenseBivariatePolynomial_eval_scale
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
public import Theorems.hex_96.hex_6e.Thm_Besicovitch_DenseUnivariate_eval_mul
public import Theorems.hex_37.hex_d3.Thm_Besicovitch_DenseUnivariate_eval_neg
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
    DenseBivariatePolynomial.eval DenseEndpoint.balance (u 0) (u 1) =
      endpointBalanceCleared (endpointCertificateS u) (endpointCertificateB u) := by
  simp only [DenseEndpoint.balance, DenseBivariatePolynomial.eval_add,
    DenseBivariatePolynomial.eval_neg, DenseBivariatePolynomial.eval_scale,
    DenseBivariatePolynomial.eval_mul, DenseBivariatePolynomial.eval_pow,
    DenseBivariatePolynomial.eval_constant, DenseEndpoint.eval_scaledS,
    DenseEndpoint.eval_scaledB, endpointBalanceCleared]
  ring
end DenseEndpoint
end Besicovitch
