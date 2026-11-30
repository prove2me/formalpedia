-- Prove2me | solution 1 for Auto.aux_whitney_psi_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:16:26.733048+00:00
-- url     : https://prove2.me/submissions/c1df3f1e-ebd8-4cfd-89c2-f64486e6a8be

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_21.hex_7d.Thm_Auto_aux_whitney_inverseFourier_decay

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 6))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ C)
    (x : ℝ) :
    |psi x| ≤ (2 : ℝ) ^ 9 * C * bracketBump x ^ 2 := by
  let q : ℝ → ℂ := FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))
  have hqCont : ContDiff ℝ 2 q := by
    let psiC : SchwartzMap ℝ ℂ :=
      psi.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    have hs : ContDiff ℝ 2 (FourierTransform.fourier psiC : ℝ → ℂ) :=
      (FourierTransform.fourier psiC).smooth 2
    have hpsiC : (psiC : ℝ → ℂ) = fun y : ℝ => (psi y : ℂ) := by
      funext y
      simp [psiC, SchwartzMap.postcompCLM_apply]
    rw [SchwartzMap.fourier_coe, hpsiC] at hs
    exact hs
  have hqSupp : tsupport q ⊆ Set.Icc (-((2 : ℝ) ^ 6)) ((2 : ℝ) ^ 6) := by
    apply closure_minimal _ isClosed_Icc
    intro z hz
    have hz' := hsupp hz
    change 1 / ((2 : ℝ) ^ 6) ≤ |z| ∧ |z| ≤ ((2 : ℝ) ^ 6) * 1 at hz'
    norm_num at hz' ⊢
    exact abs_le.mp hz'.2
  have hqzero : ∀ xi : ℝ, ‖q xi‖ ≤ C := by
    intro xi
    simpa [q] using hderiv 0 (by omega) xi
  have hqderiv : ∀ xi : ℝ, ‖iteratedDeriv 2 q xi‖ ≤ C := by
    intro xi
    simpa [q] using hderiv 2 (by omega) xi
  have hqCompact : HasCompactSupport q :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hqSupp
  have hpsiCont : Continuous (fun y : ℝ => (psi y : ℂ)) :=
    Complex.ofRealCLM.continuous.comp psi.continuous
  have hpsiInt : Integrable (fun y : ℝ => (psi y : ℂ)) := psi.integrable.ofReal
  have hqInt : Integrable q := hqCont.continuous.integrable_of_hasCompactSupport hqCompact
  have hinv : FourierTransformInv.fourierInv q = fun y : ℝ => (psi y : ℂ) := by
    dsimp [q]
    exact hpsiCont.fourierInv_fourier_eq hpsiInt hqInt
  have hdecay := aux_whitney_inverseFourier_decay q C hC hqCont hqSupp hqzero hqderiv x
  rw [hinv] at hdecay
  simpa [Complex.norm_real] using hdecay
end Auto
