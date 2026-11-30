-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismPullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:26:28.220083+00:00
-- url     : https://prove2.me/submissions/514d0923-af11-499b-8710-f88073efce6e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply
public import Theorems.hex_2f.hex_b5.Thm_Auto_aux_measurePreserving_concatVector
public import Theorems.hex_09.hex_9d.Thm_Auto_aux_measurePreserving_cubeShift
public import Theorems.hex_b8.hex_4d.Thm_Auto_aux_measurePreserving_prismTailMap
public import Theorems.hex_a8.hex_b1.Thm_Auto_aux_cubeCorner_eq_cubeShift

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) (u : RealVector k) (s : ℝ) :
    MeasurePreserving (aux_prismPullback n k hkn h i u s) volume volume := by
  let f : RealVector k → RealVector k := fun a => cubeCorner (a, a + u) h
  have hfEq : f = cubeShift k k le_rfl h u := by
    funext a
    exact aux_cubeCorner_eq_cubeShift k h a u
  have hf : MeasurePreserving f volume volume := by
    rw [hfEq]
    exact aux_measurePreserving_cubeShift k k le_rfl h u
  have hfiberCont : Continuous
      (fun p : RealVector k × RealVector (n - k) => aux_prismFiber s p.1 p.2) := by
    apply continuous_pi
    intro r
    refine Fin.cases ?_ ?_ r
    · exact (continuous_const.sub
        ((aux_continuous_coordinateSum k).comp continuous_fst)).sub
        ((aux_continuous_coordinateSum (n - k)).comp continuous_snd)
    · intro q
      exact (continuous_apply q).comp continuous_snd
  have htailCont : Continuous
      (fun p : RealVector k × RealVector (n - k) =>
        aux_prismTailMap i s p.1 p.2) := by
    apply continuous_pi
    intro r
    change Continuous (fun p : RealVector k × RealVector (n - k) =>
      aux_prismFiber s p.1 p.2 (i.succAbove r))
    exact (continuous_apply (i.succAbove r)).comp hfiberCont
  let B : RealVector k × RealVector (n - k) →
      RealVector k × RealVector (n - k) := fun p =>
    (f p.1, aux_prismTailMap i s p.1 p.2)
  have hBProd : MeasurePreserving B
      ((volume : Measure (RealVector k)).prod (volume : Measure (RealVector (n - k))))
      ((volume : Measure (RealVector k)).prod (volume : Measure (RealVector (n - k)))) := by
    have hB := MeasurePreserving.skew_product
      (μa := (volume : Measure (RealVector k))) (μb := (volume : Measure (RealVector k)))
      (μc := (volume : Measure (RealVector (n - k))))
      (μd := (volume : Measure (RealVector (n - k))))
      (g := fun a t => aux_prismTailMap i s a t) hf htailCont.measurable
      (ae_of_all _ fun a => (aux_measurePreserving_prismTailMap k (n - k) i s a).map_eq)
    simpa only [B, id_eq] using hB
  have hB : MeasurePreserving B
      (volume : Measure (RealVector k × RealVector (n - k)))
      (volume : Measure (RealVector k × RealVector (n - k))) := by
    simpa only [Measure.volume_eq_prod] using hBProd
  let e := aux_concatVectorEquiv n k hkn
  have he : MeasurePreserving e volume volume := by
    simpa [e] using aux_measurePreserving_concatVector n k hkn
  have hesymm : MeasurePreserving e.symm volume volume := he.symm e
  have hformula : aux_prismPullback n k hkn h i u s =
      fun z => e (B (e.symm z)) := by
    funext z
    change concatVector n k hkn
      (cubeCorner ((e.symm z).1, (e.symm z).1 + u) h)
      (aux_prismTailMap i s (e.symm z).1 (e.symm z).2) =
        e (B (e.symm z))
    simpa [e, B, f] using
      (aux_concatVectorEquiv_apply n k hkn
        (cubeCorner ((e.symm z).1, (e.symm z).1 + u) h)
        (aux_prismTailMap i s (e.symm z).1 (e.symm z).2)).symm
  rw [hformula]
  exact he.comp (hB.comp hesymm)
end Auto
