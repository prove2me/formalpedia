-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.normalClosure_IndexNormOneGeneratorRatioSubgroup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T03:47:31.197196+00:00
-- url     : https://prove2.me/submissions/d607053b-cf66-4e93-b6a2-e6278fac1b74

import Definitions.hex_6b.hex_13.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_SimpleTransitivity
import Definitions.hex_74.hex_55.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Projective_SpecialLinear
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_bc.hex_b4.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicDivisionAlgebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Definitions.hex_22.hex_00.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_StrongApproximation
import Theorems.hex_fb.hex_ab.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_IndexNormOneGeneratorRatioSubgroup_ne_bot
import Theorems.hex_ce.hex_5b.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_PSL_isSimpleGroup


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups SphericalHecke.LocalTopology Valued
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank) (level : Nat) :
    Subgroup.normalClosure
        (IndexNormOneGeneratorRatioSubgroup P r level :
          Set (PSL P r level)) = ⊤ := by
  letI : IsSimpleGroup (PSL P r level) :=
    PSL_isSimpleGroup P r level
  apply Subgroup.normalClosure_normal.eq_bot_or_eq_top.resolve_left
  intro hbot
  apply IndexNormOneGeneratorRatioSubgroup_ne_bot P r level
  apply le_antisymm
  · intro g hg
    have hclosure : g ∈ Subgroup.normalClosure
        (IndexNormOneGeneratorRatioSubgroup P r level :
          Set (PSL P r level)) :=
      Subgroup.subset_normalClosure hg
    rw [hbot, Subgroup.mem_bot] at hclosure
    exact hclosure
  · exact bot_le
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
