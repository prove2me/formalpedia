-- Prove2me | solution 1 for Auto.inductPositiveTermsReductionWhitneyGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:03:57.283532+00:00
-- url     : https://prove2.me/submissions/8b45da27-901d-479e-a3cf-ae836da1596a

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a9.hex_84.Thm_Auto_CincreaseDataReduction_nonneg
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_5f.hex_71.Thm_Auto_vanishingDiagonalReduction
public import Theorems.hex_dd.hex_1f.Thm_Auto_aux_windowRescale_integrable
public import Theorems.hex_33.hex_1e.Thm_Auto_aux_fourier_sub_of_integrable
public import Theorems.hex_e2.hex_35.Thm_Auto_aux_windowRescale_fourier
public import Theorems.hex_b8.hex_22.Thm_Auto_aux_windowRescale_fourier_even
public import Theorems.hex_8c.hex_ef.Thm_Auto_inductPositiveTermsReductionNonWhitneySkip
public import Theorems.hex_64.hex_44.Thm_Auto_aux_whitneyAlpha_even
public import Theorems.hex_99.hex_73.Thm_Auto_aux_whitneyAlpha_odd
public import Theorems.hex_59.hex_aa.Thm_Auto_aux_whitneyAlpha_spaced
public import Theorems.hex_1a.hex_ea.Thm_Auto_aux_whitney_phiJProperties
public import Theorems.hex_9a.hex_ed.Thm_Auto_aux_planeRescale_memW0
public import Theorems.hex_c4.hex_97.Thm_Auto_aux_planeRescale_positive
public import Theorems.hex_d3.hex_af.Thm_Auto_aux_whitney_psi_decay
public import Theorems.hex_67.hex_e6.Thm_Auto_aux_whitneyM3_cancellation_of_square_identity
public import Theorems.hex_80.hex_75.Thm_Auto_aux_whitneyM3_square_identity
public import Theorems.hex_dc.hex_ca.Thm_Auto_aux_whitneyM3_frequency_support
public import Theorems.hex_cc.hex_94.Thm_Auto_aux_whitneyM3_decay
public import Theorems.hex_4a.hex_a9.Thm_Auto_aux_whitney_positive_comparison
public import Theorems.hex_15.hex_5c.Thm_Auto_aux_whitney_fourierReal_even_of_even
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_70.hex_4e.Thm_Auto_constantPhiJProposition
public import Theorems.hex_f4.hex_f5.Thm_Auto_kernelSequenceSeminorm_add_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (hgap : ∀ j : ℤ, (2 : ℝ) ^ 11 * a (j - 1) ≤ a j)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneySequence Psi.kernel a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyGap n) := by
  classical
  rcases aux_whitney_phiJProperties phi0 phi1 hpair Psi with
    ⟨psi, hdiag, heven, hsupp, hderiv⟩
  have hCp : 0 ≤ C_phiJProperties := by
    rw [constantPhiJProposition]
    positivity
  have hpsiDecay : ∀ x : ℝ,
      |psi x| ≤ (2 : ℝ) ^ 9 * C_phiJProperties * bracketBump x ^ 2 := by
    intro x
    exact aux_whitney_psi_decay psi C_phiJProperties hCp hsupp hderiv x
  let K : ℤ → RealPlane → ℝ := fun j => aux_planeRescale (a j) Psi.kernel
  let p : ℤ → ℝ → ℝ := fun j => aux_windowRescale psi (a j)
  let f : ℤ → ℝ → ℝ := fun j x =>
    aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
      aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x
  let M3 : ℤ → RealPlane → ℝ := fun j v =>
    K j v - (2 * tensorSquare (f j) v - tensorSquare (p j) v)
  have hKmem : ∀ j : ℤ, MemW0 (K j) := by
    intro j
    dsimp [K]
    exact aux_planeRescale_memW0 _ Psi.kernel_memW0 (ha j).1
  have hpmem : ∀ j : ℤ, MemW0 (p j) := by
    intro j
    dsimp [p]
    exact aux_windowRescale_memW0 psi (ha j).1
  have hfmem : ∀ j : ℤ, MemW0 (f j) := by
    intro j
    dsimp [f]
    exact aux_memW0_sub
      (aux_windowRescale_memW0 phi0
        (mul_pos (zpow_pos (by norm_num) _) (ha j).1))
      (aux_windowRescale_memW0 phi1
        (mul_pos (zpow_pos (by norm_num) _) (ha j).1))
  have hM3mem : ∀ j : ℤ, MemW0 (M3 j) := by
    intro j
    dsimp [M3]
    exact aux_memW0_sub (hKmem j)
      (aux_memW0_sub
        (aux_memW0_const_mul_nonneg (aux_memW0_tensorSquare _ (hfmem j)) 2 (by norm_num))
        (aux_memW0_tensorSquare _ (hpmem j)))
  have hpEven (j : ℤ) (xi : ℝ) :
      aux_fourierReal (p j) (-xi) = aux_fourierReal (p j) xi := by
    have ht : 0 < a j := (ha j).1
    calc
      aux_fourierReal (p j) (-xi) = aux_fourierReal psi (a j * (-xi)) := by
        dsimp [p]
        rw [aux_fourierReal_eq_fourier,
          aux_windowRescale_fourier (a j) ht psi (-xi),
          ← aux_fourierReal_eq_fourier psi]
      _ = aux_fourierReal psi (-(a j * xi)) := by congr 1; ring
      _ = aux_fourierReal psi (a j * xi) :=
        aux_whitney_fourierReal_even_of_even psi heven (a j * xi)
      _ = aux_fourierReal (p j) xi := by
        symm
        dsimp [p]
        rw [aux_fourierReal_eq_fourier,
          aux_windowRescale_fourier (a j) ht psi xi,
          ← aux_fourierReal_eq_fourier psi]
  have hfEven (j : ℤ) (xi : ℝ) :
      aux_fourierReal (f j) (-xi) = aux_fourierReal (f j) xi := by
    have ht0 : 0 < (2 : ℝ) ^ (-5 : ℤ) * a j :=
      mul_pos (zpow_pos (by norm_num) _) (ha j).1
    have ht1 : 0 < (2 : ℝ) ^ (5 : ℤ) * a j :=
      mul_pos (zpow_pos (by norm_num) _) (ha j).1
    dsimp [f]
    repeat' rw [aux_fourierReal_eq_fourier]
    rw [aux_fourier_sub_of_integrable _ _
      (aux_windowRescale_integrable phi0 _ ht0)
      (aux_windowRescale_integrable phi1 _ ht1) (-xi),
      aux_fourier_sub_of_integrable _ _
      (aux_windowRescale_integrable phi0 _ ht0)
      (aux_windowRescale_integrable phi1 _ ht1) xi,
      aux_windowRescale_fourier_even phi0 hpair.1 ht0 xi,
      aux_windowRescale_fourier_even phi1 hpair.2.1 ht1 xi]
  have hM3cancel : ∀ j xi, aux_fourierPlane (M3 j) (xi, -xi) = 0 := by
    intro j xi
    dsimp [M3]
    exact aux_whitneyM3_cancellation_of_square_identity (K j) (p j) (f j)
      (hKmem j) (hpmem j) (hfmem j) xi (hpEven j xi) (hfEven j xi)
      (aux_whitneyM3_square_identity a ha phi0 phi1 psi Psi hdiag j xi)
  let c : ℝ := (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2)
  have hc : 0 < c := by
    dsimp [c]
    have hCu : 0 < C_uniPair := by norm_num [C_uniPair]
    exact mul_pos (by positivity)
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hCu) (sq_nonneg _))
  have hM3decay : ∀ j v, |M3 j v| ≤ c *
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2) := by
    intro j v
    dsimp [M3, K, p, f, c]
    exact aux_whitneyM3_decay a ha phi0 phi1 psi hpair Psi hpsiDecay j v
  let D : ReductionData := aux_whitneyData a ha M3 c hc hM3mem hM3cancel hM3decay
  have hDsupport : aux_frequencyDiagonalBound D := by
    intro j z hz
    change z ∈ Function.support
      (aux_planeFourier (fun v => c⁻¹ * M3 j v)) at hz
    have hnonzero : aux_planeFourier (fun v => c⁻¹ * M3 j v) z ≠ 0 :=
      Function.mem_support.mp hz
    rw [aux_planeFourier_const_mul] at hnonzero
    apply aux_whitneyM3_frequency_support a ha hgap phi0 phi1 psi hpair Psi hsupp j
    apply Function.mem_support.mpr
    intro hzero
    exact hnonzero (by rw [hzero, mul_zero])
  have hD := vanishingDiagonalReduction hn D hDsupport
  have hCdiag : 0 ≤ C_diagonalBandReduction := by
    unfold C_diagonalBandReduction
    exact add_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) CincreaseDataReduction_nonneg)
  have hM3eq : (fun j => aux_liftPlaneKernel (M3 j)) =
      (fun j y => c * aux_liftPlaneKernel (D.kernel j) y) := by
    funext j y
    change M3 j (y.1 0, y.2 0) = c * (c⁻¹ * M3 j (y.1 0, y.2 0))
    field_simp [ne_of_gt hc]
  have hM3bound :
      kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j => aux_liftPlaneKernel (M3 j)) ≤
        ENNReal.ofReal (c * C_diagonalBandReduction) := by
    rw [hM3eq, aux_kernelSequenceSeminorm_const_mul (by omega) (by omega) c hc.le]
    calc
      ENNReal.ofReal c * kernelSequenceSeminorm n 1 (by omega) (by omega)
          (fun j => aux_liftPlaneKernel (D.kernel j)) ≤
        ENNReal.ofReal c * ENNReal.ofReal C_diagonalBandReduction :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = ENNReal.ofReal (c * C_diagonalBandReduction) :=
        (ENNReal.ofReal_mul hc.le).symm
  let alpha : ℤ → ℝ := aux_whitneyAlpha a
  have halpha : SpacedSequence alpha := by
    dsimp [alpha]
    exact aux_whitneyAlpha_spaced a ha hgap
  have hskip := inductPositiveTermsReductionNonWhitneySkip hn alpha halpha phi0 phi1 hpair
  let M2 : KernelSequence 1 := fun j => aux_liftPlaneKernel (2 * tensorSquare (f j))
  have hM2mem : MemKernelSequence 1 M2 := by
    intro j
    dsimp [M2]
    exact liftPlaneKernel_memW0 _
      (aux_memW0_const_mul_nonneg (aux_memW0_tensorSquare _ (hfmem j)) 2 (by norm_num))
  have hM2eq : M2 = fun j y => 2 * aux_nonWhitneySkipSequence phi0 phi1 alpha j y := by
    funext j y
    dsimp [M2, f, alpha, aux_nonWhitneySkipSequence, aux_liftPlaneKernel]
    rw [aux_whitneyAlpha_even, aux_whitneyAlpha_odd]
  have hM2bound :
      kernelSequenceSeminorm n 1 (by omega) (by omega) M2 ≤
        ENNReal.ofReal (2 * C_inductPositiveTermsReductionNonWhitneySkip n) := by
    rw [hM2eq, aux_kernelSequenceSeminorm_const_mul (by omega) (by omega) 2 (by norm_num)]
    calc
      ENNReal.ofReal 2 * kernelSequenceSeminorm n 1 (by omega) (by omega)
          (aux_nonWhitneySkipSequence phi0 phi1 alpha) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal
          (C_inductPositiveTermsReductionNonWhitneySkip n) :=
        mul_le_mul_of_nonneg_left hskip (by positivity)
      _ = ENNReal.ofReal (2 * C_inductPositiveTermsReductionNonWhitneySkip n) :=
        (ENNReal.ofReal_mul (by norm_num)).symm
  have hKpos : ∀ j g, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * K j v := by
    intro j g hg
    dsimp [K]
    exact aux_planeRescale_positive Psi.kernel Psi.positive (ha j).1 g hg
  let M0 : KernelSequence 1 := fun j =>
    aux_liftPlaneKernel (fun v => K j v + tensorSquare (p j) v)
  have hpositive :
      kernelSequenceSeminorm n 1 (by omega) (by omega)
        (aux_whitneySequence Psi.kernel a) ≤
      kernelSequenceSeminorm n 1 (by omega) (by omega) M0 := by
    change kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j => aux_liftPlaneKernel (K j)) ≤ _
    exact aux_whitney_positive_comparison hn K p hKmem hpmem hKpos
  have hM3liftmem : MemKernelSequence 1
      (fun j => aux_liftPlaneKernel (M3 j)) := by
    intro j
    exact liftPlaneKernel_memW0 _ (hM3mem j)
  have hdecomp : M0 = fun j y => M2 j y + aux_liftPlaneKernel (M3 j) y := by
    funext j y
    dsimp [M0, M2, M3, aux_liftPlaneKernel, tensorSquare]
    ring
  have hCskip : 0 ≤ C_inductPositiveTermsReductionNonWhitneySkip n := by
    unfold C_inductPositiveTermsReductionNonWhitneySkip
    apply mul_nonneg
    · exact Real.rpow_nonneg (by norm_num) _
    · unfold C_inductPositiveTermsReductionNonWhitney
      apply add_nonneg
      · norm_num [C_oneScaleEstimateWindow, C_uniPair]
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by positivity)) hCdiag
  have htwoSkip : 0 ≤ 2 * C_inductPositiveTermsReductionNonWhitneySkip n :=
    mul_nonneg (by norm_num) hCskip
  have hprod : 0 ≤ c * C_diagonalBandReduction := mul_nonneg hc.le hCdiag
  calc
    kernelSequenceSeminorm n 1 (by omega) (by omega)
        (aux_whitneySequence Psi.kernel a) ≤
      kernelSequenceSeminorm n 1 (by omega) (by omega) M0 := hpositive
    _ = kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j y => M2 j y + aux_liftPlaneKernel (M3 j) y) := by rw [hdecomp]
    _ ≤ kernelSequenceSeminorm n 1 (by omega) (by omega) M2 +
        kernelSequenceSeminorm n 1 (by omega) (by omega)
          (fun j => aux_liftPlaneKernel (M3 j)) :=
      kernelSequenceSeminorm_add_le (by omega) (by omega) _ _ hM2mem hM3liftmem
    _ ≤ ENNReal.ofReal (2 * C_inductPositiveTermsReductionNonWhitneySkip n) +
        ENNReal.ofReal (c * C_diagonalBandReduction) :=
      add_le_add hM2bound hM3bound
    _ = ENNReal.ofReal
        (2 * C_inductPositiveTermsReductionNonWhitneySkip n +
          c * C_diagonalBandReduction) :=
      (ENNReal.ofReal_add htwoSkip hprod).symm
    _ = ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyGap n) := by
      rfl
end Auto
