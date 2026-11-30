-- Prove2me | solution 1 for DirichletTransform.tendstoLocallyUniformlyOn_iteratedFDeriv_regCarlsonSPartialSum_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:55.081138+00:00
-- url     : https://prove2.me/submissions/c268b10c-8892-4d2f-9627-dac862494e1b

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
public import Theorems.hex_12.hex_b1.Thm_DirichletTransform_analyticOnNhd_regCarlsonSPartialSum_joint
public import Theorems.hex_88.hex_31.Thm_DirichletTransform_tendstoLocallyUniformlyOn_regCarlsonSPartialSum_joint
public import Theorems.hex_fd.hex_2b.Thm_TendstoLocallyUniformlyOn_iteratedFDeriv_pi


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedFDeriv ℂ k
      (fun q : Sum ι ι → ℂ => regCarlsonSPartialSum N (fun i => q (.inr i)) (fun i => q (.inl i))))
      (iteratedFDeriv ℂ k (fun q : Sum ι ι → ℂ =>
        regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i)))) Filter.atTop Set.univ :=
  tendstoLocallyUniformlyOn_regCarlsonSPartialSum_joint.iteratedFDeriv_pi
    (Filter.Eventually.of_forall analyticOnNhd_regCarlsonSPartialSum_joint) isOpen_univ k
end DirichletTransform
