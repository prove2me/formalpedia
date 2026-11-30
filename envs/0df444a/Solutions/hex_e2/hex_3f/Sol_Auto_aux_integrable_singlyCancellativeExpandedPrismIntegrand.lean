-- Prove2me | solution 1 for Auto.aux_integrable_singlyCancellativeExpandedPrismIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:45:21.783132+00:00
-- url     : https://prove2.me/submissions/f76ec400-4dcf-44b7-8ac7-14c47d02d889

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_a8.hex_4b.Thm_Auto_aux_measurable_prismPullback
public import Theorems.hex_40.hex_4e.Thm_Auto_aux_measurePreserving_prismPullbackSkewScalar
public import Theorems.hex_e5.hex_f8.Thm_Auto_aux_memW0_singlyCancellativeExpandedKernel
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
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : ((RealVector k × ℝ) × ℝ) × RealVector n =>
      aux_singlyCancellativeExpandedKernel k rho phi p.1 *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i)
            (aux_prismPullback n k hkn h i p.1.1.1 p.1.1.2 p.2)) := by
  classical
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let I := (Fin k → Fin 2) × Fin (n - k + 1)
  let a : I := (fun _ => 0, 0)
  let P : I → ((RealVector k × ℝ) × ℝ) × RealVector n → ℝ := fun hi w =>
    F (prismIndex hk hkn hi.2)
      (aux_prismPullback n k hkn hi.1 hi.2 w.1.1.1 w.1.1.2 w.2)
  let D : ((RealVector k × ℝ) × ℝ) × RealVector n → ℝ := fun w =>
    aux_singlyCancellativeExpandedKernel k rho phi w.1 * P a w
  let R : ((RealVector k × ℝ) × ℝ) × RealVector n → ℝ := fun w =>
    ∏ hi ∈ (Finset.univ.erase a), P hi w
  let C : ℝ := ∏ hi ∈ (Finset.univ.erase a),
    SchwartzMap.seminorm ℝ 0 0 (F (prismIndex hk hkn hi.2))
  let H : ((RealVector k × ℝ) × ℝ) × RealVector n → ℝ := fun w =>
    aux_singlyCancellativeExpandedKernel k rho phi w.1 * ∏ hi : I, P hi w
  have hExpanded : MemW0 (aux_singlyCancellativeExpandedKernel k rho phi) :=
    aux_memW0_singlyCancellativeExpandedKernel k rho hrho phi hphi
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hPmeas (hi : I) : Measurable (P hi) := by
    dsimp [P]
    have hparams : Measurable
        (fun w : ((RealVector k × ℝ) × ℝ) × RealVector n => (w.1.1, w.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (F (prismIndex hk hkn hi.2)).continuous.measurable.comp
      ((aux_measurable_prismPullback n k hkn hi.1 hi.2).comp hparams)
  have hHmeas : Measurable H := by
    dsimp [H]
    apply (hExpanded.aux_continuous.measurable.comp measurable_fst).mul
    apply Finset.measurable_fun_prod Finset.univ
    intro hi _
    exact hPmeas hi
  have hRbound (w : ((RealVector k × ℝ) × ℝ) × RealVector n) :
      ‖R w‖ ≤ C := by
    dsimp [R, C]
    calc
      ‖∏ hi ∈ Finset.univ.erase a, P hi w‖ ≤
          ∏ hi ∈ Finset.univ.erase a, ‖P hi w‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ hi ∈ Finset.univ.erase a,
          SchwartzMap.seminorm ℝ 0 0 (F (prismIndex hk hkn hi.2)) := by
          gcongr with hi hhi
          exact (F (prismIndex hk hkn hi.2)).norm_le_seminorm ℝ _
  have hfactor (w : ((RealVector k × ℝ) × ℝ) × RealVector n) :
      H w = D w * R w := by
    dsimp [H, D, R]
    rw [← Finset.mul_prod_erase Finset.univ (fun hi => P hi w)
      (Finset.mem_univ a)]
    ring
  have hbound (w : ((RealVector k × ℝ) × ℝ) × RealVector n) :
      ‖H w‖ ≤ C * ‖D w‖ := by
    rw [hfactor]
    calc
      ‖D w * R w‖ = ‖D w‖ * ‖R w‖ := norm_mul _ _
      _ ≤ ‖D w‖ * C := mul_le_mul_of_nonneg_left (hRbound w) (norm_nonneg _)
      _ = C * ‖D w‖ := mul_comm _ _
  have hExpandedInt : Integrable (aux_singlyCancellativeExpandedKernel k rho phi) :=
    aux_memW0_integrable_of_addHaar hExpanded
  have hFint : Integrable (F (prismIndex hk hkn a.2) : RealVector n → ℝ) :=
    (F (prismIndex hk hkn a.2)).integrable
  have hTensorInt : Integrable (fun w : ((RealVector k × ℝ) × ℝ) × RealVector n =>
      aux_singlyCancellativeExpandedKernel k rho phi w.1 *
        F (prismIndex hk hkn a.2) w.2) := hExpandedInt.mul_prod hFint
  have hD : Integrable D := by
    have hmp := aux_measurePreserving_prismPullbackSkewScalar n k hkn a.1 a.2
    have hcomp := hmp.integrable_comp_of_integrable hTensorInt
    simpa [D, P, Function.comp_def] using hcomp
  have hH : Integrable H := by
    have hDom : Integrable (fun w => C * ‖D w‖) := hD.norm.const_mul C
    exact hDom.mono' hHmeas.aestronglyMeasurable (ae_of_all _ hbound)
  convert hH using 1
  funext p
  dsimp [H, P]
  congr 1
  rw [← Fintype.prod_prod_type']
end Auto
