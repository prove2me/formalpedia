-- Prove2me | solution 1 for HsVirial.bond_prod_of_subset_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:16.475056+00:00
-- url     : https://prove2.me/submissions/1ae6ffe5-518e-47fa-8cbd-df9af8ccff29

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_20.hex_2e.Thm_HsVirial_matroidParitySign_eq_neg_one_pow
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
omit [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution {x : Sym2 V → Bool}
    {A : Finset (Sym2 V)} (hA : A ⊆ activeEdgeFinset x) :
    (∏ e ∈ A, bond x e) = matroidParitySign A.card := by
  calc
    (∏ e ∈ A, bond x e) = ∏ _e ∈ A, (-1 : Int) := by
      apply Finset.prod_congr rfl
      intro e he
      have he' := hA he
      have heactive : activeEdge x e := by
        simpa [activeEdgeFinset] using he'
      simp [bond, heactive]
    _ = (-1 : Int) ^ A.card := by simp
    _ = matroidParitySign A.card := by
      rw [matroidParitySign_eq_neg_one_pow]
end HsVirial
