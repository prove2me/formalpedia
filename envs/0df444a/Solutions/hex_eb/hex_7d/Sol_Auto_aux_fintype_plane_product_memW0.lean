-- Prove2me | solution 1 for Auto.aux_fintype_plane_product_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:02:09.75696+00:00
-- url     : https://prove2.me/submissions/4c675793-0d67-4cfa-82d4-8f09e4864867

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_97.hex_52.Thm_Auto_MemW0_aux_comp_continuousLinearEquiv_between_of_integrable_radius
public import Theorems.hex_49.hex_be.Thm_Auto_MemW0_aux_fintype_tensor_comp_injective
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_f9.hex_33.Thm_P2M_Auto_aux_integrable_wienerEnvelope_of_integrable__1e1fced5a7d3


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (f : Fin d → RealPlane → ℝ) (hf : ∀ a, MemW0 (f a)) :
    MemW0 (fun y : RealVector d × RealVector d =>
      ∏ a, f a (y.1 a, y.2 a)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] RealVector d :=
    EuclideanSpace.equiv (Fin d) ℝ
  let e2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] RealPlane :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let g : ∀ a : Fin d, EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun a z => f a (e2 z)
  let π : ∀ a : Fin d,
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) := fun a =>
    e2.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.proj a).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d))))).prod
        ((ContinuousLinearMap.proj a).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d))))))
  have hg : ∀ a, MemW0 (g a) := by
    intro a
    exact aux_memW0_comp_continuousLinearEquiv (hf a) e2
  have hπ : Function.Injective (ContinuousLinearMap.pi π) := by
    intro u v huv
    apply Prod.ext
    · apply e.injective
      funext a
      have ha := congrFun huv a
      have ha' := congrArg e2 ha
      change (e u.1 a, e u.2 a) = (e v.1 a, e v.2 a) at ha'
      exact congrArg Prod.fst ha'
    · apply e.injective
      funext a
      have ha := congrFun huv a
      have ha' := congrArg e2 ha
      change (e u.1 a, e u.2 a) = (e v.1 a, e v.2 a) at ha'
      exact congrArg Prod.snd ha'
  have hE : MemW0 (fun uv :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ∏ a, g a (π a uv)) :=
    MemW0.aux_fintype_tensor_comp_injective hg π hπ
  let : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by infer_instance
  let : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector d × RealVector d)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hraw : MemW0 (fun y : RealVector d × RealVector d =>
      (∏ a, g a (π a ((e.prodCongr e).symm y)))) :=
    hE.aux_comp_continuousLinearEquiv_between_of_integrable_radius
      (e.prodCongr e).symm
      (aux_integrable_wienerEnvelope_of_integrable' hE.1 zero_lt_one (norm_nonneg _) hE.2)
  convert hraw using 1
  funext y
  apply Finset.prod_congr rfl
  intro a ha
  simp [g, π, e, e2]
end Auto
