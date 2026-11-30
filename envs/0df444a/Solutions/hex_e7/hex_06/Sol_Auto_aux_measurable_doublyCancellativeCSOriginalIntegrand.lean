-- Prove2me | solution 1 for Auto.aux_measurable_doublyCancellativeCSOriginalIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:33.905989+00:00
-- url     : https://prove2.me/submissions/4fdb26ee-f556-46f2-9d39-f53df186940f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous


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
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Measurable (aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F) := by
  unfold aux_doublyCancellativeCSOriginalIntegrand
  have hArg : Measurable (fun p : aux_doublyCancellativeCSOriginalSpace n k =>
      (p.1.1.1.2 - p.1.1.1.1,
        coordinateSum p.1.1.1.1 + coordinateSum p.1.1.2 - p.1.2 - p.2)) := by
    exact (((continuous_snd.comp (continuous_fst.comp
      (continuous_fst.comp continuous_fst))).sub
      (continuous_fst.comp (continuous_fst.comp
        (continuous_fst.comp continuous_fst)))).prodMk
      (((((aux_continuous_coordinateSum k).comp
        (continuous_fst.comp (continuous_fst.comp
          (continuous_fst.comp continuous_fst)))).add
        ((aux_continuous_coordinateSum (n - k + 1)).comp
          (continuous_snd.comp (continuous_fst.comp continuous_fst)))).sub
          (continuous_snd.comp continuous_fst)).sub continuous_snd)).measurable
  have hProd : Measurable (fun p : aux_doublyCancellativeCSOriginalSpace n k =>
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn p.1.1.1 p.1.1.2 h i)) := by
    apply Finset.measurable_fun_prod Finset.univ
    intro h _
    apply Finset.measurable_fun_prod Finset.univ
    intro i _
    have hpoint : Continuous (fun p : aux_doublyCancellativeCSOriginalSpace n k =>
        prismPoint hk hkn p.1.1.1 p.1.1.2 h i) := by
      apply continuous_pi
      intro a
      by_cases ha : a.1 < k
      · by_cases hh : h ⟨a.1, ha⟩ = 0
        · simp only [prismPoint, concatVector, ha, ↓reduceDIte, cubeCorner, hh,
            Fin.isValue, ↓reduceIte]
          exact (continuous_apply (⟨a.1, ha⟩ : Fin k)).comp
            (continuous_fst.comp (continuous_fst.comp
              (continuous_fst.comp continuous_fst)))
        · simp only [prismPoint, concatVector, ha, ↓reduceDIte, cubeCorner,
            Fin.isValue, hh, ↓reduceIte]
          exact (continuous_apply (⟨a.1, ha⟩ : Fin k)).comp
            (continuous_snd.comp (continuous_fst.comp
              (continuous_fst.comp continuous_fst)))
      · simp only [prismPoint, concatVector, ha, ↓reduceDIte, eraseVector]
        exact (continuous_apply (i.succAbove ⟨a.1 - k, by omega⟩)).comp
          (continuous_snd.comp (continuous_fst.comp continuous_fst))
    exact (F (prismIndex hk hkn i)).continuous.measurable.comp hpoint.measurable
  exact (((hrho.aux_continuous.measurable.comp hArg).mul
    (hphi.aux_continuous.measurable.comp (measurable_snd.comp measurable_fst))).mul
      (hphi.aux_continuous.measurable.comp measurable_snd)).mul hProd
end Auto
