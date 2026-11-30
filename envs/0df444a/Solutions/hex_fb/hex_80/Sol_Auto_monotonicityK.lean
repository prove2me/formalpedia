-- Prove2me | solution 1 for Auto.monotonicityK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:33.802335+00:00
-- url     : https://prove2.me/submissions/73832337-7a8f-4437-a6d8-e85789f5209e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_43.hex_4d.Thm_Auto_aux_memW0_positivityKernel
public import Theorems.hex_bf.hex_86.Thm_Auto_positivityKernel_nonnegative
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_f4.hex_d4.Thm_Auto_aux_prismBrascampLiebForm_sub
public import Theorems.hex_f2.hex_17.Thm_Auto_aux_monotonicityKernel_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k + 1 ≤ n) (rho rhotilde : KKernel k)
    (hrho : MemW0 rho) (hrhotilde : MemW0 rhotilde)
    (_hrho_nonneg : ∀ u, 0 ≤ rho u) (hrho_le : ∀ u, rho u ≤ rhotilde u)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    prismBrascampLiebForm n (k + 1) (by omega) hkn
      (monotonicityKernel k rho phi) (fun i x => F i x) ≤
      prismBrascampLiebForm n (k + 1) (by omega) hkn
        (monotonicityKernel k rhotilde phi) (fun i x => F i x) := by
  have hdelta : MemW0 (fun x => rhotilde x - rho x) := aux_memW0_sub hrhotilde hrho
  have hdelta_nonneg (x : RealVector k × ℝ) : 0 ≤ rhotilde x - rho x :=
    sub_nonneg.mpr (hrho_le x)
  have hKrho : MemW0 (monotonicityKernel k rho phi) :=
    aux_memW0_positivityKernel k rho hrho phi hphi (Fin.last k)
  have hKrhotilde : MemW0 (monotonicityKernel k rhotilde phi) :=
    aux_memW0_positivityKernel k rhotilde hrhotilde phi hphi (Fin.last k)
  have hlinear := aux_prismBrascampLiebForm_sub n (k + 1) (by omega) hkn
    (monotonicityKernel k rhotilde phi) (monotonicityKernel k rho phi)
    hKrhotilde hKrho F
  have hkernel := aux_monotonicityKernel_sub k rho rhotilde hrho hrhotilde phi hphi
  have hpositive : 0 ≤
      prismBrascampLiebForm n (k + 1) (by omega) hkn
        (monotonicityKernel k (fun x => rhotilde x - rho x) phi) (fun i x => F i x) := by
    exact positivityKernel_nonnegative n k hk hkn (fun x => rhotilde x - rho x) hdelta
      hdelta_nonneg phi hphi (Fin.last k) F hF
  have hdifference :
      prismBrascampLiebForm n (k + 1) (by omega) hkn
          (monotonicityKernel k rhotilde phi) (fun i x => F i x) -
        prismBrascampLiebForm n (k + 1) (by omega) hkn
          (monotonicityKernel k rho phi) (fun i x => F i x) =
        prismBrascampLiebForm n (k + 1) (by omega) hkn
          (monotonicityKernel k (fun x => rhotilde x - rho x) phi) (fun i x => F i x) := by
    rw [hlinear, hkernel]
  linarith
end Auto
