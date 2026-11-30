-- Prove2me | solution 1 for Auto.aux_memLp_singlyCancellativeCSRawA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:53.425141+00:00
-- url     : https://prove2.me/submissions/abf7c689-7f36-466e-8454-47f4285078bd

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_f7.hex_0c.Thm_Auto_aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe
public import Theorems.hex_62.hex_fe.Thm_Auto_aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv
public import Theorems.hex_6a.hex_d0.Thm_Auto_aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct
public import Theorems.hex_66.hex_0d.Thm_Auto_aux_singlyCancellativeA2_kernelFactor_comp_coordinates
public import Theorems.hex_b2.hex_e3.Thm_Auto_aux_memLp_singlyCancellativeCSRawA_of_integrable_source
public import Theorems.hex_9c.hex_fb.Thm_Auto_aux_integrable_singlyCancellativeLiftA2TargetIntegrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k d : ℕ) (hk : 1 ≤ k) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p) 2 volume := by
  apply aux_memLp_singlyCancellativeCSRawA_of_integrable_source
    k d hk rho hrho phi hphi F
  have hcomp : Integrable
      ((fun z : aux_singlyCancellativeA2Target k d =>
        aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
          aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z) ∘
        aux_singlyCancellativeA2CoordinatesGroupedEquiv k d) :=
    (aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv
      k d).integrable_comp_of_integrable
      (aux_integrable_singlyCancellativeLiftA2TargetIntegrand k d rho hrho phi hphi F)
  refine hcomp.congr ?_
  filter_upwards [] with s
  simp only [Function.comp_apply]
  rw [aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe]
  rw [aux_singlyCancellativeA2_kernelFactor_comp_coordinates,
    aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct]
end Auto
