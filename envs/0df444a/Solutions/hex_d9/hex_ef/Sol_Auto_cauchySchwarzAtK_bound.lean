-- Prove2me | solution 1 for Auto.cauchySchwarzAtK_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:21.98288+00:00
-- url     : https://prove2.me/submissions/c7eb34e7-daf1-4a9e-9907-415791c22656

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_28.hex_18.Thm_Auto_mToK_eLpNorm_one_le
public import Theorems.hex_42.hex_44.Thm_Auto_aux_abs_mToK_le_mToK_abs
public import Theorems.hex_f5.hex_1b.Thm_Auto_aux_mToK_abs_nonnegative
public import Theorems.hex_61.hex_48.Thm_Auto_aux_singlyCancellativeLift_eq_sum_monotonicity
public import Theorems.hex_b2.hex_06.Thm_Auto_aux_mToK_cauchySchwarzKernel_eq_singlyCancellative
public import Theorems.hex_0a.hex_c4.Thm_Auto_aux_mToK_cauchySchwarzLift
public import Theorems.hex_4d.hex_65.Thm_Auto_aux_prismBrascampLiebForm_finset_sum
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_43.hex_4d.Thm_Auto_aux_memW0_positivityKernel
public import Theorems.hex_fb.hex_80.Thm_Auto_monotonicityK
public import Theorems.hex_bf.hex_86.Thm_Auto_positivityKernel_nonnegative
public import Theorems.hex_77.hex_c4.Thm_Auto_singlyCancellativeCauchySchwarz_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n - 1) (hJ : 1 ≤ J)
    (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) (i : Fin k)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |prismForm n k hk (by omega)
      (cauchySchwarzKernel rho phi i) (fun a x => F a x)| ≤
      Real.sqrt |prismForm n (k + 1) (by omega) (by omega)
        (cauchySchwarzLift rho phi) (fun a x => F a x)| *
        Real.sqrt (∑ j, (eLpNorm (rho j) 1 volume).toReal) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector k × RealVector k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let Krho : Fin J → KKernel k := fun j => mToK k hk (rho j)
  let Kabs : Fin J → KKernel k := fun j => mToK k hk (fun y => |rho j y|)
  have hKrho (j : Fin J) : MemW0 (Krho j) := by
    dsimp [Krho]
    exact mToK_memW0 n k hk (by omega) (rho j) (hrho j)
  have hKabs (j : Fin J) : MemW0 (Kabs j) := by
    dsimp [Kabs]
    exact mToK_memW0 n k hk (by omega) (fun y => |rho j y|)
      (aux_memW0_abs (hrho j))
  have hCS := singlyCancellativeCauchySchwarz_bound n k J hJ hk (by omega)
    Krho phi hKrho hphi F hF
  have hCS' :
      |prismForm n k hk (by omega)
        (cauchySchwarzKernel rho phi i) (fun a x => F a x)| ^ 2 ≤
        prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J Krho phi) (fun a x => F a x) *
          ∑ j, (eLpNorm (Krho j) 1 volume).toReal := by
    change |prismBrascampLiebForm n k hk (by omega)
      (mToK k hk (cauchySchwarzKernel rho phi i))
        (fun a x => F a x)| ^ 2 ≤ _
    rw [aux_mToK_cauchySchwarzKernel_eq_singlyCancellative k J hk rho phi hrho hphi i]
    simpa [Krho] using hCS
  have hKabs_nonneg (j : Fin J) (u : RealVector k × ℝ) : 0 ≤ Kabs j u := by
    dsimp [Kabs]
    exact aux_mToK_abs_nonnegative k hk (rho j) u
  have hKabs_ge_abs (j : Fin J) (u : RealVector k × ℝ) :
      |Krho j u| ≤ Kabs j u := by
    dsimp [Krho, Kabs]
    exact aux_abs_mToK_le_mToK_abs k hk (rho j) u
  have hMono (j : Fin J) :
      prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (monotonicityKernel k (fun u => |Krho j u|) (phi j)) (fun a x => F a x) ≤
        prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (monotonicityKernel k (Kabs j) (phi j)) (fun a x => F a x) := by
    exact monotonicityK n k hk (by omega) (fun u => |Krho j u|) (Kabs j)
      (aux_memW0_abs (hKrho j)) (hKabs j) (fun u => abs_nonneg _)
      (hKabs_ge_abs j) (phi j) (hphi j) F hF
  have hMonoLeftW (j : Fin J) :
      MemW0 (monotonicityKernel k (fun u => |Krho j u|) (phi j)) := by
    simpa [monotonicityKernel] using aux_memW0_positivityKernel k
      (fun u => |Krho j u|) (aux_memW0_abs (hKrho j)) (phi j) (hphi j) (Fin.last k)
  have hMonoRightW (j : Fin J) :
      MemW0 (monotonicityKernel k (Kabs j) (phi j)) := by
    simpa [monotonicityKernel] using aux_memW0_positivityKernel k
      (Kabs j) (hKabs j) (phi j) (hphi j) (Fin.last k)
  have hPos (j : Fin J) :
      0 ≤ prismBrascampLiebForm n (k + 1) (by omega) (by omega)
        (monotonicityKernel k (fun u => |Krho j u|) (phi j)) (fun a x => F a x) := by
    simpa [monotonicityKernel] using positivityKernel_nonnegative n k hk (by omega)
      (fun u => |Krho j u|) (aux_memW0_abs (hKrho j)) (fun u => abs_nonneg _)
      (phi j) (hphi j) (Fin.last k) F hF
  have hLiftKabs : singlyCancellativeLift k J Kabs phi = fun u =>
      ∑ j, monotonicityKernel k (Kabs j) (phi j) u := by
    rw [aux_singlyCancellativeLift_eq_sum_monotonicity]
    have habs (j : Fin J) : (fun u => |Kabs j u|) = Kabs j := by
      funext u
      exact abs_of_nonneg (hKabs_nonneg j u)
    simp_rw [habs]
  have hAeq :
      prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J Krho phi) (fun a x => F a x) =
        ∑ j, prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (monotonicityKernel k (fun u => |Krho j u|) (phi j)) (fun a x => F a x) := by
    rw [aux_singlyCancellativeLift_eq_sum_monotonicity]
    exact aux_prismBrascampLiebForm_finset_sum n (k + 1) J (by omega) (by omega)
      (fun j => monotonicityKernel k (fun u => |Krho j u|) (phi j)) hMonoLeftW F
  have hBeq :
      prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J Kabs phi) (fun a x => F a x) =
        ∑ j, prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (monotonicityKernel k (Kabs j) (phi j)) (fun a x => F a x) := by
    rw [hLiftKabs]
    exact aux_prismBrascampLiebForm_finset_sum n (k + 1) J (by omega) (by omega)
      (fun j => monotonicityKernel k (Kabs j) (phi j)) hMonoRightW F
  have hA_nonneg : 0 ≤ prismBrascampLiebForm n (k + 1) (by omega) (by omega)
      (singlyCancellativeLift k J Krho phi) (fun a x => F a x) := by
    rw [hAeq]
    exact Finset.sum_nonneg (fun j _ => hPos j)
  have hA_le_B :
      prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J Krho phi) (fun a x => F a x) ≤
        prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J Kabs phi) (fun a x => F a x) := by
    rw [hAeq, hBeq]
    exact Finset.sum_le_sum (fun j _ => hMono j)
  have hNormSum : ∑ j, (eLpNorm (Krho j) 1 volume).toReal ≤
      ∑ j, (eLpNorm (rho j) 1 volume).toReal := by
    apply Finset.sum_le_sum
    intro j _
    have hcontract : eLpNorm (Krho j) 1 volume ≤ eLpNorm (rho j) 1 volume := by
      dsimp [Krho]
      exact mToK_eLpNorm_one_le n k hk (by omega) (rho j) (hrho j)
    have htop : eLpNorm (rho j) 1 volume ≠ ∞ :=
      (memLp_one_iff_integrable.mpr
        (aux_memW0_integrable_of_addHaar (hrho j))).eLpNorm_ne_top
    exact ENNReal.toReal_mono htop hcontract
  have hMLift : mToK (k + 1) (by omega) (cauchySchwarzLift rho phi) =
      singlyCancellativeLift k J Kabs phi := by
    simpa [Kabs] using aux_mToK_cauchySchwarzLift k J hk rho phi hrho hphi
  have hB_nonneg : 0 ≤ prismBrascampLiebForm n (k + 1) (by omega) (by omega)
      (singlyCancellativeLift k J Kabs phi) (fun a x => F a x) :=
    hA_nonneg.trans hA_le_B
  have hNorm_nonneg : 0 ≤ ∑ j, (eLpNorm (Krho j) 1 volume).toReal := by
    exact Finset.sum_nonneg (fun j _ => ENNReal.toReal_nonneg)
  have hSquareB :
      |prismForm n k hk (by omega)
        (cauchySchwarzKernel rho phi i) (fun a x => F a x)| ^ 2 ≤
        prismBrascampLiebForm n (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J Kabs phi) (fun a x => F a x) *
            ∑ j, (eLpNorm (rho j) 1 volume).toReal := by
    calc
      |prismForm n k hk (by omega)
        (cauchySchwarzKernel rho phi i) (fun a x => F a x)| ^ 2 ≤
          prismBrascampLiebForm n (k + 1) (by omega) (by omega)
            (singlyCancellativeLift k J Krho phi) (fun a x => F a x) *
              ∑ j, (eLpNorm (Krho j) 1 volume).toReal := hCS'
      _ ≤ prismBrascampLiebForm n (k + 1) (by omega) (by omega)
            (singlyCancellativeLift k J Kabs phi) (fun a x => F a x) *
              ∑ j, (eLpNorm (Krho j) 1 volume).toReal :=
          mul_le_mul_of_nonneg_right hA_le_B hNorm_nonneg
      _ ≤ prismBrascampLiebForm n (k + 1) (by omega) (by omega)
            (singlyCancellativeLift k J Kabs phi) (fun a x => F a x) *
              ∑ j, (eLpNorm (rho j) 1 volume).toReal :=
          mul_le_mul_of_nonneg_left hNormSum hB_nonneg
  have hSquare :
      |prismForm n k hk (by omega)
        (cauchySchwarzKernel rho phi i) (fun a x => F a x)| ^ 2 ≤
      prismForm n (k + 1) (by omega) (by omega)
          (cauchySchwarzLift rho phi) (fun a x => F a x) *
            ∑ j, (eLpNorm (rho j) 1 volume).toReal := by
    change _ ≤ prismBrascampLiebForm n (k + 1) (by omega) (by omega)
      (mToK (k + 1) (by omega) (cauchySchwarzLift rho phi)) (fun a x => F a x) * _
    rw [hMLift]
    exact hSquareB
  have hLiftM_nonneg : 0 ≤ prismForm n (k + 1) (by omega) (by omega)
      (cauchySchwarzLift rho phi) (fun a x => F a x) := by
    change 0 ≤ prismBrascampLiebForm n (k + 1) (by omega) (by omega)
      (mToK (k + 1) (by omega) (cauchySchwarzLift rho phi)) (fun a x => F a x)
    rw [hMLift]
    exact hB_nonneg
  have hTarget_nonneg : 0 ≤
      Real.sqrt |prismForm n (k + 1) (by omega) (by omega)
        (cauchySchwarzLift rho phi) (fun a x => F a x)| *
        Real.sqrt (∑ j, (eLpNorm (rho j) 1 volume).toReal) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hTarget_sq :
      (Real.sqrt |prismForm n (k + 1) (by omega) (by omega)
        (cauchySchwarzLift rho phi) (fun a x => F a x)| *
        Real.sqrt (∑ j, (eLpNorm (rho j) 1 volume).toReal)) ^ 2 =
        prismForm n (k + 1) (by omega) (by omega)
          (cauchySchwarzLift rho phi) (fun a x => F a x) *
            ∑ j, (eLpNorm (rho j) 1 volume).toReal := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (by positivity)]
    rw [abs_of_nonneg hLiftM_nonneg]
  apply (sq_le_sq₀ (abs_nonneg _) hTarget_nonneg).mp
  rw [hTarget_sq]
  exact hSquare
end Auto
