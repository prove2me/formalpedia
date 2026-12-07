-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.critical_original_survival_infimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:15:12.900214+00:00
-- url     : https://prove2.me/submissions/e10ffc9e-db70-45ec-83ba-6ffd826ac6ab

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_af.hex_72.Thm_Kyprianou_Ch10_Grey_actual_finite_extinction_equals_integer_zero_supremum
import Theorems.hex_e2.hex_29.Thm_Kyprianou_Ch10_Grey_grey_actual_extinction_probability_formula
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinctionProbability)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hcrit : HasRightSlope (Mechanism.psi T) (0 : EReal))
    (hg : MechanismGrows T) (hG : GreyAtInfinity T) (x : Time) :
    (⨅ n : ℕ, Y.law x {w | Y.process ((n : Time)+1) w ≠ 0}) = 0 := by
  letI := Y.probability x
  have hNo : ¬ SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨r,hr,hneg⟩
    rw [tendsto_nhds_unique hr hcrit] at hneg
    exact (lt_irrefl _) hneg
  have hRoot : Progeny.rightmostRoot (Mechanism.psi T) = 0 := by
    by_contra h
    exact hNo ((positive_root_iff_supercritical T hk hg).mp (pos_iff_ne_zero.mpr h))
  have hE : extinctionProbability Y x = 1 := by
    rw [grey_actual_extinction_probability_formula Y T hM hCd hT hk hg hG x,hRoot]
    simp [Immigration.expNegExtended]
  rw [actual_finite_extinction_equals_integer_zero_supremum Y T hM hCd hT x] at hE
  calc
    _ = ⨅ n : ℕ, 1 - Y.law x {w | Y.process ((n : Time)+1) w = 0} := by
      apply iInf_congr
      intro n
      exact prob_compl_eq_one_sub (measurableSet_eq_fun (Y.measurable_coordinate _) measurable_const)
    _ = 0 := by rw [← ENNReal.sub_iSup ENNReal.one_ne_top,hE,tsub_self]
