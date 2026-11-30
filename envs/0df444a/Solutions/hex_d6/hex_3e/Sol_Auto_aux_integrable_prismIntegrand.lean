-- Prove2me | solution 1 for Auto.aux_integrable_prismIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:29.993584+00:00
-- url     : https://prove2.me/submissions/fd46b4f3-34eb-41fa-a211-3a06c1062f87

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_a8.hex_4b.Thm_Auto_aux_measurable_prismPullback
public import Theorems.hex_aa.hex_73.Thm_Auto_aux_measurePreserving_prismPullbackSkew
public import Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
public import Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates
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
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (K : KKernel k) (hK : MemW0 K)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
      K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (prismPoint hk hkn p.1 p.2 h i)) := by
  classical
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × RealVector n)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let I := (Fin k → Fin 2) × Fin (n - k + 1)
  let a : I := (fun _ => 0, 0)
  let P : I → (RealVector k × ℝ) × RealVector n → ℝ := fun hi w =>
    F (prismIndex hk hkn hi.2)
      (aux_prismPullback n k hkn hi.1 hi.2 w.1.1 w.1.2 w.2)
  let D : (RealVector k × ℝ) × RealVector n → ℝ := fun w =>
    K w.1 * P a w
  let R : (RealVector k × ℝ) × RealVector n → ℝ := fun w =>
    ∏ hi ∈ (Finset.univ.erase a), P hi w
  let C : ℝ := ∏ hi ∈ (Finset.univ.erase a),
    SchwartzMap.seminorm ℝ 0 0 (F (prismIndex hk hkn hi.2))
  let H : (RealVector k × ℝ) × RealVector n → ℝ := fun w =>
    K w.1 * ∏ hi : I, P hi w
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hPmeas (hi : I) : Measurable (P hi) := by
    dsimp [P]
    exact (F (prismIndex hk hkn hi.2)).continuous.measurable.comp
      (aux_measurable_prismPullback n k hkn hi.1 hi.2)
  have hHmeas : Measurable H := by
    dsimp [H]
    apply (hK.aux_continuous.measurable.comp measurable_fst).mul
    apply Finset.measurable_fun_prod Finset.univ
    intro hi _
    exact hPmeas hi
  have hRbound (w : (RealVector k × ℝ) × RealVector n) : ‖R w‖ ≤ C := by
    dsimp [R, C]
    calc
      ‖∏ hi ∈ Finset.univ.erase a, P hi w‖ ≤
          ∏ hi ∈ Finset.univ.erase a, ‖P hi w‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ hi ∈ Finset.univ.erase a,
          SchwartzMap.seminorm ℝ 0 0 (F (prismIndex hk hkn hi.2)) := by
          gcongr with hi hhi
          exact (F (prismIndex hk hkn hi.2)).norm_le_seminorm ℝ _
  have hfactor (w : (RealVector k × ℝ) × RealVector n) : H w = D w * R w := by
    dsimp [H, D, R]
    rw [← Finset.mul_prod_erase Finset.univ (fun hi => P hi w)
      (Finset.mem_univ a)]
    ring
  have hbound (w : (RealVector k × ℝ) × RealVector n) : ‖H w‖ ≤ C * ‖D w‖ := by
    rw [hfactor]
    calc
      ‖D w * R w‖ = ‖D w‖ * ‖R w‖ := norm_mul _ _
      _ ≤ ‖D w‖ * C := mul_le_mul_of_nonneg_left (hRbound w) (norm_nonneg _)
      _ = C * ‖D w‖ := mul_comm _ _
  have hKint : Integrable K := aux_memW0_integrable_of_addHaar hK
  have hFint : Integrable (F (prismIndex hk hkn a.2) : RealVector n → ℝ) :=
    (F (prismIndex hk hkn a.2)).integrable
  have hTensorInt : Integrable (fun w : (RealVector k × ℝ) × RealVector n =>
      K w.1 * F (prismIndex hk hkn a.2) w.2) := hKint.mul_prod hFint
  have hD : Integrable D := by
    have hmp := aux_measurePreserving_prismPullbackSkew n k hkn a.1 a.2
    have hcomp := hmp.integrable_comp_of_integrable hTensorInt
    simpa [D, P, Function.comp_def] using hcomp
  have hH : Integrable H := by
    have hDom : Integrable (fun w => C * ‖D w‖) := hD.norm.const_mul C
    exact hDom.mono' hHmeas.aestronglyMeasurable (ae_of_all _ hbound)
  let G : (RealVector k × RealVector k) × RealVector (n - k + 1) → ℝ := fun p =>
    K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn p.1 p.2 h i)
  have hpointCont (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
      Continuous (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
        prismPoint hk hkn p.1 p.2 h i) := by
    apply continuous_pi
    intro j
    unfold prismPoint concatVector
    split_ifs with hj
    · unfold cubeCorner
      split_ifs <;> fun_prop
    · unfold eraseVector
      fun_prop
  have hprodGCont : Continuous
      (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (prismPoint hk hkn p.1 p.2 h i)) := by
    apply continuous_finsetProd Finset.univ
    intro h _
    apply continuous_finsetProd Finset.univ
    intro i _
    exact (F (prismIndex hk hkn i)).continuous.comp (hpointCont h i)
  have hkernelArgCont : Continuous
      (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
        (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2)) := by
    have hu : Continuous (fun p : (RealVector k × RealVector k) ×
        RealVector (n - k + 1) => p.1.2 - p.1.1) :=
      (continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)
    have hs : Continuous (fun p : (RealVector k × RealVector k) ×
        RealVector (n - k + 1) => coordinateSum p.1.1 + coordinateSum p.2) :=
      ((aux_continuous_coordinateSum k).comp (continuous_fst.comp continuous_fst)).add
        ((aux_continuous_coordinateSum (n - k + 1)).comp continuous_snd)
    exact hu.prodMk hs
  have hGmeas : Measurable G := by
    dsimp [G]
    exact ((hK.aux_continuous.comp hkernelArgCont).mul hprodGCont).measurable
  have hAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : RealVector k × (ℝ × RealVector n) ≃ᵐ
        (RealVector k × ℝ) × RealVector n) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := ℝ)
      (γ₁ := RealVector n)).symm
  have hGH : G ∘ aux_prismCoordinates n k hkn =
      H ∘ (MeasurableEquiv.prodAssoc.symm : RealVector k × (ℝ × RealVector n) ≃ᵐ
        (RealVector k × ℝ) × RealVector n) := by
    funext w
    dsimp [G, H, P]
    rw [aux_prismCoordinates_kernelArguments n k hkn w.1 w.2.1 w.2.2]
    congr 1
    rw [← Fintype.prod_prod_type'
      (fun h i => F (prismIndex hk hkn i)
        (prismPoint hk hkn (aux_prismCoordinates n k hkn w).1
          (aux_prismCoordinates n k hkn w).2 h i))]
    apply Finset.prod_congr rfl
    intro hi _
    exact congrArg (F (prismIndex hk hkn hi.2))
      (aux_prismPoint_eq_prismPullbackCoordinates n k hk hkn w.1 w.2.1 w.2.2 hi.1 hi.2)
  have hGcomp : Integrable (G ∘ aux_prismCoordinates n k hkn) := by
    rw [hGH]
    exact hAssoc.integrable_comp_of_integrable hH
  have hG := ((aux_measurePreserving_prismCoordinates n k hkn).integrable_comp
    hGmeas.aestronglyMeasurable).mp hGcomp
  simpa [G] using hG
end Auto
