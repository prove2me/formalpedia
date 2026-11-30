-- Prove2me | solution 1 for ProbabilityTheory.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:36:45.691512+00:00
-- url     : https://prove2.me/submissions/36628af9-f0ba-42b6-9929-762c2a523924

import Theorems.hex_76.hex_ee.Thm_ENNReal_lintegral_Lp_finsum_le
import Theorems.hex_51.hex_c8.Thm_ENNReal_lintegral_Lp_finsum_le_u0027__p2m_913460851a09
import Theorems.hex_73.hex_29.Thm_ENNReal_rpow_finsetSum_le_finsetSum_rpow
import Theorems.hex_74.hex_9d.Thm_Finset_Nonempty_sSup_eq_max_u0027__p2m_c7f74e461e03
import Theorems.hex_30.hex_28.Thm_Finset_edist_nearestPt_le
import Theorems.hex_0b.hex_16.Thm_Finset_iInf_eq_min_u0027__image_p2m_960a642c6ecc
import Theorems.hex_0e.hex_5e.Thm_Finset_iInf_mem_image
import Theorems.hex_c0.hex_60.Thm_Finset_iSup_eq_max_u0027__image_p2m_614479a4dbd0
import Theorems.hex_de.hex_b1.Thm_Finset_nearestPt_mem
import Theorems.hex_02.hex_af.Thm_Metric_HasCoveringExponent_ediam_le
import Theorems.hex_e8.hex_6e.Thm_Metric_IsCover_edist_nearestPt_le
import Theorems.hex_3b.hex_56.Thm_ProbabilityTheory_aemeasurable_pair_of_aemeasurable
import Theorems.hex_ac.hex_a5.Thm_Set_Finite_iInf_mem_image
import Theorems.hex_12.hex_1b.Thm_Set_Finite_lt_iInf_iff
import Theorems.hex_6d.hex_c0.Thm_chainingSeq_chainingSeq
import Theorems.hex_66.hex_a2.Thm_chainingSeq_mem
import Theorems.hex_87.hex_2f.Thm_chainingSeq_of_le
import Theorems.hex_29.hex_b0.Thm_chainingSeq_of_lt
import Theorems.hex_81.hex_af.Thm_chainingSeq_self
import Theorems.hex_bd.hex_06.Thm_edist_chainingSeq_add_one
import Theorems.hex_58.hex_de.Thm_edist_chainingSeq_add_one_self
import Theorems.hex_5d.hex_5b.Thm_edist_chainingSeq_le
import Theorems.hex_33.hex_36.Thm_edist_chainingSeq_le_sum
import Theorems.hex_9d.hex_4d.Thm_edist_chainingSeq_le_sum_edist
import Theorems.hex_64.hex_ce.Thm_edist_chainingSeq_le_sum_edist_u0027__p2m_d78b624fb2ad
import Theorems.hex_8c.hex_3c.Thm_edist_chainingSeq_pow_two_le
import Theorems.hex_7b.hex_9a.Thm_edist_nearestPt_le_add_dist
import Theorems.hex_a9.hex_d8.Thm_edist_nearestPt_nearestPt_le_add
import Theorems.hex_f5.hex_ac.Thm_edist_nearestPt_succ_le_two_mul
import Theorems.hex_55.hex_09.Thm_iSup_edist_le_iSup_edist_chainingSeq
import Theorems.hex_79.hex_42.Thm_iSup_edist_rpow_le_iSup_edist_chainingSeq
import Theorems.hex_14.hex_1a.Thm_isCoverWithBoundedCoveringNumber_Ico_nnreal_BM8fd8dc52
import Theorems.hex_4e.hex_92.Thm_rpow_lintegral_le
import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.EMetricSpace.PairReduction

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/


open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

open ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

theorem solution (hX : IsAEKolmogorovProcess X P p q M)
    {T' : Set T} (hT' : T'.Countable)
    (h : ∀ s ∈ T', ∀ t ∈ T', edist s t = 0) :
    ∫⁻ ω, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p ∂P = 0 := by
  have : Countable T' := by simp [hT']
  refine (lintegral_eq_zero_iff' ?_).mpr ?_
  · exact AEMeasurable.iSup (fun s ↦ AEMeasurable.iSup (fun t ↦ hX.aemeasurable_edist.pow_const _))
  suffices ∀ᵐ ω ∂P, ∀ s : T', ∀ t : T', edist (X s ω) (X t ω) = 0 by
    filter_upwards [this] with ω hω
    simp [hω, hX.p_pos]
  simp_rw [ae_all_iff]
  exact fun s t ↦ hX.edist_eq_zero (h s.1 s.2 t.1 t.2)
