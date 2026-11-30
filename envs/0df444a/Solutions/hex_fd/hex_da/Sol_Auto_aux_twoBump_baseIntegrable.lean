-- Prove2me | solution 1 for Auto.aux_twoBump_baseIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:43.935177+00:00
-- url     : https://prove2.me/submissions/697721bf-2bdc-4800-9f91-4cde52981120

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℝ) (hn : 1 < n) :
    Integrable (fun x : ℝ => (1 + |x|) ^ (-n)) := by
  have hIoiRaw : IntegrableOn (fun x : ℝ => (x + 1) ^ (-n)) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (a := -n) (m := 1) (c := 0) (by linarith) (by norm_num)
  have hIoi : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-n)) (Set.Ioi 0) := by
    refine hIoiRaw.congr_fun ?_ measurableSet_Ioi
    intro x hx
    change (x + 1) ^ (-n) = (1 + |x|) ^ (-n)
    rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    congr 1
    ring
  have hIic : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-n)) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hset : (fun x : ℝ => -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
      ext x
      simp
    rw [hset]
    change IntegrableOn (fun x : ℝ => (1 + |-x|) ^ (-n)) (Set.Ici 0)
    simp only [abs_neg]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hIoi
  simpa only [Set.Iic_union_Ioi, Measure.restrict_univ] using (hIic.union hIoi).integrable
end Auto
